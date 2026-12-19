//! Pure-Rust context-matched unified-diff patcher and core source overlay builder.
//! Replaces `scripts/core-overlay.py` with zero Python, `patch`, or symlink dependencies.

use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static OVERLAY_STAGING_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone)]
pub struct FilePatch {
    pub path: String,
    pub hunks: Vec<Hunk>,
}

#[derive(Debug, Clone)]
pub struct Hunk {
    pub old_start: usize,
    pub lines: Vec<HunkLine>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HunkLine {
    Context(String),
    Remove(String),
    Add(String),
}

/// Parse a unified diff into per-file patches.
/// Tracks `@@ -old_start[,old_count] +new_start[,new_count] @@` remaining line counts
/// so removed/added lines starting with `--- ` or `+++ ` inside a hunk body are never
/// misparsed as new file headers.
pub fn parse_unified_diff(diff: &str) -> Result<Vec<FilePatch>, String> {
    let mut files = Vec::new();
    let mut current_file: Option<FilePatch> = None;
    let mut current_hunk: Option<Hunk> = None;
    let mut rem_old: usize = 0;
    let mut rem_new: usize = 0;

    for raw_line in diff.lines() {
        let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
        let in_active_hunk = current_hunk.is_some() && (rem_old > 0 || rem_new > 0);

        if !in_active_hunk && line.starts_with("--- ") {
            if let Some(h) = current_hunk.take()
                && let Some(f) = current_file.as_mut()
            {
                f.hunks.push(h);
            }
            if let Some(f) = current_file.take() {
                files.push(f);
            }
            continue;
        }
        if !in_active_hunk && let Some(rest) = line.strip_prefix("+++ ") {
            let trimmed = rest.split('\t').next().unwrap_or(rest).trim();
            let rel = trimmed.strip_prefix("b/").unwrap_or(trimmed).to_string();
            current_file = Some(FilePatch {
                path: rel,
                hunks: Vec::new(),
            });
            continue;
        }
        if !in_active_hunk && line.starts_with("@@ ") {
            if let Some(h) = current_hunk.take()
                && let Some(f) = current_file.as_mut()
            {
                f.hunks.push(h);
            }
            let (old_start, old_count, new_count) = parse_hunk_header(line)
                .ok_or_else(|| format!("malformed unified diff hunk header: {line}"))?;
            rem_old = old_count;
            rem_new = new_count;
            current_hunk = Some(Hunk {
                old_start,
                lines: Vec::new(),
            });
            continue;
        }
        if let Some(hunk) = current_hunk.as_mut() {
            if let Some(text) = line.strip_prefix(' ') {
                hunk.lines.push(HunkLine::Context(text.to_string()));
                rem_old = rem_old.saturating_sub(1);
                rem_new = rem_new.saturating_sub(1);
            } else if let Some(text) = line.strip_prefix('-') {
                hunk.lines.push(HunkLine::Remove(text.to_string()));
                rem_old = rem_old.saturating_sub(1);
            } else if let Some(text) = line.strip_prefix('+') {
                hunk.lines.push(HunkLine::Add(text.to_string()));
                rem_new = rem_new.saturating_sub(1);
            } else if line.starts_with('\\') {
                // "\ No newline at end of file"
                continue;
            } else if line.is_empty() && in_active_hunk {
                // Empty context line in diffs that strip trailing spaces
                hunk.lines.push(HunkLine::Context(String::new()));
                rem_old = rem_old.saturating_sub(1);
                rem_new = rem_new.saturating_sub(1);
            }
        }
    }

    if let Some(h) = current_hunk.take()
        && let Some(f) = current_file.as_mut()
    {
        f.hunks.push(h);
    }
    if let Some(f) = current_file.take() {
        files.push(f);
    }

    if files.is_empty() {
        return Err("unified diff contained no file entries".into());
    }
    Ok(files)
}

fn parse_range(spec: &str) -> Option<(usize, usize)> {
    if let Some((start_s, count_s)) = spec.split_once(',') {
        Some((
            start_s.parse::<usize>().ok()?,
            count_s.parse::<usize>().ok()?,
        ))
    } else {
        Some((spec.parse::<usize>().ok()?, 1))
    }
}

fn parse_hunk_header(header: &str) -> Option<(usize, usize, usize)> {
    // Format: @@ -278,7 +278,7 @@ ... (counts default to 1 when omitted)
    let inner = header.strip_prefix("@@ ")?;
    let end = inner.find(" @@")?;
    let mut parts = inner[..end].split_whitespace();
    let old_spec = parts.next()?.strip_prefix('-')?;
    let new_spec = parts.next()?.strip_prefix('+')?;
    let (old_start, old_count) = parse_range(old_spec)?;
    let (_new_start, new_count) = parse_range(new_spec)?;
    Some((old_start, old_count, new_count))
}

/// Apply parsed hunks to a file's text using resilient context matching.
/// Returns `(patched_text, notes)` where `notes` records any line-offset drift or fallback matches.
pub fn apply_file_patch(
    file_label: &str,
    content: &str,
    hunks: &[Hunk],
) -> Result<(String, Vec<String>), String> {
    let uses_crlf = content.contains("\r\n");
    let trailing_newline = content.ends_with('\n');
    let mut lines: Vec<String> = content
        .split('\n')
        .map(|l| l.strip_suffix('\r').unwrap_or(l).to_string())
        .collect();
    if trailing_newline && lines.last().is_some_and(|l| l.is_empty()) {
        lines.pop();
    }

    let mut notes = Vec::new();
    let mut delta: isize = 0;

    for (hunk_idx, hunk) in hunks.iter().enumerate() {
        let old_pat: Vec<&str> = hunk
            .lines
            .iter()
            .filter_map(|l| match l {
                HunkLine::Context(s) | HunkLine::Remove(s) => Some(s.as_str()),
                HunkLine::Add(_) => None,
            })
            .collect();
        let new_pat: Vec<&str> = hunk
            .lines
            .iter()
            .filter_map(|l| match l {
                HunkLine::Context(s) | HunkLine::Add(s) => Some(s.as_str()),
                HunkLine::Remove(_) => None,
            })
            .collect();

        let expected = hunk.old_start.saturating_sub(1) as isize + delta;
        let expected_idx = expected.clamp(0, lines.len() as isize) as usize;

        if let Some(pos) = find_nearest_match(&lines, &old_pat, expected_idx) {
            let drift = pos as isize - expected;
            if drift != 0 {
                notes.push(format!(
                    "{file_label}: hunk #{} matched with line offset {drift:+} (line {})",
                    hunk_idx + 1,
                    pos + 1
                ));
            }
            let replacement: Vec<String> = new_pat.iter().map(|s| (*s).to_string()).collect();
            let old_len = old_pat.len();
            let new_len = replacement.len();
            lines.splice(pos..pos + old_len, replacement);
            delta += (new_len as isize) - (old_len as isize);
            continue;
        }

        // Idempotency check: maybe this hunk is already applied.
        if let Some(pos) = find_nearest_match(&lines, &new_pat, expected_idx) {
            notes.push(format!(
                "{file_label}: hunk #{} already applied at line {}",
                hunk_idx + 1,
                pos + 1
            ));
            continue;
        }

        // Trimmed-context fallback: shrink leading/trailing context lines when upstream
        // tweaked adjacent comments or imports, requiring a unique match in the file.
        if let Some((pos, trimmed_old_len, replacement, fuzz)) =
            try_trimmed_context(&lines, hunk, expected_idx)
        {
            notes.push(format!(
                "{file_label}: hunk #{} matched with trimmed context (fuzz={fuzz}) at line {}",
                hunk_idx + 1,
                pos + 1
            ));
            let new_len = replacement.len();
            lines.splice(pos..pos + trimmed_old_len, replacement);
            delta += (new_len as isize) - (trimmed_old_len as isize);
            continue;
        }

        // Diagnostic on failure: show expected lines and any lines matching the first removed line.
        let mut msg = format!(
            "patch failed for {file_label} (hunk #{} near line {}):\n  expected context/removed lines:\n",
            hunk_idx + 1,
            hunk.old_start
        );
        for l in &old_pat {
            msg.push_str(&format!("    {l}\n"));
        }
        if let Some(first_rem) = hunk.lines.iter().find_map(|l| match l {
            HunkLine::Remove(s) => Some(s.trim()),
            _ => None,
        }) && !first_rem.is_empty()
        {
            let hits: Vec<usize> = lines
                .iter()
                .enumerate()
                .filter(|(_, l)| l.contains(first_rem))
                .map(|(i, _)| i + 1)
                .take(5)
                .collect();
            if hits.is_empty() {
                msg.push_str(&format!(
                    "  note: removed text `{first_rem}` was not found anywhere in {file_label}; upstream nightly may have moved or refactored it.\n"
                ));
            } else {
                msg.push_str(&format!(
                    "  note: removed text `{first_rem}` appeared at line(s) {hits:?} with different surrounding context.\n"
                ));
            }
        }
        return Err(msg);
    }

    let sep = if uses_crlf { "\r\n" } else { "\n" };
    let mut out = lines.join(sep);
    if trailing_newline {
        out.push_str(sep);
    }
    Ok((out, notes))
}

fn find_nearest_match(lines: &[String], pat: &[&str], center: usize) -> Option<usize> {
    if pat.is_empty() || pat.len() > lines.len() {
        return None;
    }
    let max_start = lines.len() - pat.len();
    let center = center.min(max_start);
    let matches_at = |idx: usize| -> bool {
        lines[idx..idx + pat.len()]
            .iter()
            .zip(pat.iter())
            .all(|(a, b)| a.as_str() == *b)
    };
    if matches_at(center) {
        return Some(center);
    }
    let max_dist = center.max(max_start - center);
    for d in 1..=max_dist {
        if center + d <= max_start && matches_at(center + d) {
            return Some(center + d);
        }
        if d <= center && matches_at(center - d) {
            return Some(center - d);
        }
    }
    None
}

fn try_trimmed_context(
    lines: &[String],
    hunk: &Hunk,
    expected_idx: usize,
) -> Option<(usize, usize, Vec<String>, usize)> {
    let lead_ctx = hunk
        .lines
        .iter()
        .take_while(|l| matches!(l, HunkLine::Context(_)))
        .count();
    let trail_ctx = hunk
        .lines
        .iter()
        .rev()
        .take_while(|l| matches!(l, HunkLine::Context(_)))
        .count();
    let max_fuzz = lead_ctx.max(trail_ctx);
    if max_fuzz == 0 {
        return None;
    }

    for fuzz in 1..=max_fuzz {
        let drop_lead = fuzz.min(lead_ctx);
        let drop_trail = fuzz.min(trail_ctx);
        let slice = &hunk.lines[drop_lead..hunk.lines.len() - drop_trail];
        let old_pat: Vec<&str> = slice
            .iter()
            .filter_map(|l| match l {
                HunkLine::Context(s) | HunkLine::Remove(s) => Some(s.as_str()),
                HunkLine::Add(_) => None,
            })
            .collect();
        let new_pat: Vec<String> = slice
            .iter()
            .filter_map(|l| match l {
                HunkLine::Context(s) | HunkLine::Add(s) => Some(s.clone()),
                HunkLine::Remove(_) => None,
            })
            .collect();
        if old_pat.is_empty() || old_pat.len() > lines.len() {
            continue;
        }
        // Require either a unique match across the entire file, or a match very close to expected.
        let mut all_matches = Vec::new();
        for idx in 0..=(lines.len() - old_pat.len()) {
            if lines[idx..idx + old_pat.len()]
                .iter()
                .zip(old_pat.iter())
                .all(|(a, b)| a.as_str() == *b)
            {
                all_matches.push(idx);
            }
        }
        if all_matches.len() == 1 {
            return Some((all_matches[0], old_pat.len(), new_pat, fuzz));
        }
        if !all_matches.is_empty() {
            // Pick closest only if strictly closer than any other match and within 40 lines
            let mut ranked: Vec<(usize, usize)> = all_matches
                .into_iter()
                .map(|i| (i.abs_diff(expected_idx), i))
                .collect();
            ranked.sort_by_key(|(d, _)| *d);
            if ranked[0].0 <= 40 && (ranked.len() == 1 || ranked[0].0 * 2 < ranked[1].0) {
                return Some((ranked[0].1, old_pat.len(), new_pat, fuzz));
            }
        }
    }
    None
}

/// Validate that a unified-diff target path stays strictly inside `dest_root`.
pub fn validate_safe_rel_path(rel: &str) -> Result<PathBuf, String> {
    if rel.is_empty() {
        return Err("empty patch target path".into());
    }
    let p = Path::new(rel);
    let mut clean = PathBuf::new();
    for comp in p.components() {
        match comp {
            Component::Normal(seg) => clean.push(seg),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "unsafe patch target path `{rel}` escapes overlay root"
                ));
            }
        }
    }
    if clean.as_os_str().is_empty() {
        return Err(format!("empty normalized patch target path `{rel}`"));
    }
    Ok(clean)
}

/// Apply a unified diff file to files rooted at `dest_root`.
pub fn apply_patch_file(dest_root: &Path, patch_path: &Path) -> Result<Vec<String>, String> {
    let diff_text = fs::read_to_string(patch_path)
        .map_err(|e| format!("reading patch {}: {e}", patch_path.display()))?;
    let file_patches = parse_unified_diff(&diff_text)?;
    let mut all_notes = Vec::new();

    for fp in &file_patches {
        let rel = validate_safe_rel_path(&fp.path)?;
        let target = dest_root.join(&rel);
        let original = fs::read_to_string(&target)
            .map_err(|e| format!("reading patch target {}: {e}", target.display()))?;
        let (patched, notes) = apply_file_patch(&fp.path, &original, &fp.hunks)?;
        fs::write(&target, patched)
            .map_err(|e| format!("writing patched file {}: {e}", target.display()))?;
        all_notes.extend(notes);
    }

    Ok(all_notes)
}

/// Recursively copy `src` into `dst` (creating `dst` if needed, zero symlinks).
pub fn copy_dir_recursive(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("creating {}: {e}", dst.display()))?;
    let entries = fs::read_dir(src).map_err(|e| format!("reading dir {}: {e}", src.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry in {}: {e}", src.display()))?;
        let file_type = entry
            .file_type()
            .map_err(|e| format!("stat {}: {e}", entry.path().display()))?;
        let src_path = entry.path();
        let dst_path = dst.join(entry.file_name());
        if file_type.is_dir() {
            copy_dir_recursive(&src_path, &dst_path)?;
        } else if file_type.is_file() {
            fs::copy(&src_path, &dst_path).map_err(|e| {
                format!(
                    "copying {} -> {}: {e}",
                    src_path.display(),
                    dst_path.display()
                )
            })?;
        }
    }
    Ok(())
}

struct StagingCleanup(Option<PathBuf>);

impl Drop for StagingCleanup {
    fn drop(&mut self) {
        if let Some(p) = self.0.take() {
            let _ = fs::remove_dir_all(p);
        }
    }
}

/// Build the private `library/` overlay under `sysroot_out/library` (no symlinks)
/// and apply `patch_path` using our pure-Rust context-matched unified-diff patcher.
/// Stages into a sibling directory and swaps only after copying & patching succeed.
pub fn build_core_overlay(
    rust_src_library: &Path,
    sysroot_out: &Path,
    patch_path: &Path,
) -> Result<Vec<String>, String> {
    fs::create_dir_all(sysroot_out)
        .map_err(|e| format!("creating {}: {e}", sysroot_out.display()))?;

    let seq = OVERLAY_STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
    let staging_root = sysroot_out.join(format!("overlay-staging-{}-{seq}", std::process::id()));
    if staging_root.exists() {
        fs::remove_dir_all(&staging_root)
            .map_err(|e| format!("cleaning old staging {}: {e}", staging_root.display()))?;
    }
    let mut guard = StagingCleanup(Some(staging_root.clone()));

    let staging_lib = staging_root.join("library");
    fs::create_dir_all(&staging_lib)
        .map_err(|e| format!("creating overlay staging {}: {e}", staging_lib.display()))?;

    // Copy the crates needed to compile `core`, `compiler_builtins`, and `alloc` without symlinks.
    const NEEDED_DIRS: &[&str] = &[
        "core",
        "stdarch",
        "portable-simd",
        "compiler-builtins",
        "alloc",
    ];
    for name in NEEDED_DIRS {
        let src_dir = rust_src_library.join(name);
        if !src_dir.is_dir() {
            return Err(format!(
                "expected rust-src directory missing: {}",
                src_dir.display()
            ));
        }
        copy_dir_recursive(&src_dir, &staging_lib.join(name))?;
    }

    let notes = apply_patch_file(&staging_root, patch_path)?;

    let dest_lib = sysroot_out.join("library");
    if dest_lib.exists() {
        fs::remove_dir_all(&dest_lib)
            .map_err(|e| format!("cleaning old overlay {}: {e}", dest_lib.display()))?;
    }
    fs::rename(&staging_lib, &dest_lib).map_err(|e| {
        format!(
            "promoting staged overlay {} -> {}: {e}",
            staging_lib.display(),
            dest_lib.display()
        )
    })?;
    // Clean up now-empty staging root.
    if let Some(p) = guard.0.take() {
        let _ = fs::remove_dir_all(p);
    }
    Ok(notes)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_DIFF: &str = "\
--- a/library/core/src/hint.rs
+++ b/library/core/src/hint.rs
@@ -5,7 +5,7 @@
             miri_spin_loop();
         }
-        target_arch = \"x86\" => {
+        all(target_arch = \"x86\", not(target_pointer_width = \"16\")) => {
             // SAFETY: x86
             crate::arch::x86::_mm_pause()
         }
";

    #[test]
    fn exact_and_shifted_line_offsets() {
        let patches = parse_unified_diff(SAMPLE_DIFF).unwrap();
        assert_eq!(patches.len(), 1);
        assert_eq!(patches[0].path, "library/core/src/hint.rs");

        // Shifted down by 10 extra lines AND CRLF line endings
        let mut src = String::new();
        for i in 0..10 {
            src.push_str(&format!("// header {i}\r\n"));
        }
        src.push_str(
            "            miri_spin_loop();\r\n        }\r\n        target_arch = \"x86\" => {\r\n            // SAFETY: x86\r\n            crate::arch::x86::_mm_pause()\r\n        }\r\n",
        );

        let (patched, notes) = apply_file_patch(&patches[0].path, &src, &patches[0].hunks).unwrap();
        assert!(
            patched.contains(
                "all(target_arch = \"x86\", not(target_pointer_width = \"16\")) => {\r\n"
            )
        );
        assert!(!notes.is_empty());

        // Re-applying is idempotent
        let (patched2, notes2) =
            apply_file_patch(&patches[0].path, &patched, &patches[0].hunks).unwrap();
        assert_eq!(patched2, patched);
        assert!(notes2.iter().any(|n| n.contains("already applied")));
    }

    #[test]
    fn trimmed_context_fallback_works() {
        let patches = parse_unified_diff(SAMPLE_DIFF).unwrap();
        // Outer context line changed, inner lines match uniquely
        let src = "\
            different_top_line();
        }
        target_arch = \"x86\" => {
            // SAFETY: x86
            crate::arch::x86::_mm_pause()
        }
";
        let (patched, notes) = apply_file_patch(&patches[0].path, src, &patches[0].hunks).unwrap();
        assert!(patched.contains("not(target_pointer_width = \"16\")"));
        assert!(notes.iter().any(|n| n.contains("trimmed context")));
    }

    #[test]
    fn hunk_body_with_triple_dash_and_plus_lines_parses_cleanly() {
        let diff = "\
--- a/sample.txt
+++ b/sample.txt
@@ -1,3 +1,3 @@
 header
--- old dashed comment
+++ new plus line
 footer
";
        let patches = parse_unified_diff(diff).unwrap();
        assert_eq!(patches.len(), 1);
        assert_eq!(patches[0].hunks.len(), 1);
        let src = "header\n-- old dashed comment\nfooter\n";
        let (patched, _) = apply_file_patch("sample.txt", src, &patches[0].hunks).unwrap();
        assert_eq!(patched, "header\n++ new plus line\nfooter\n");
    }

    #[test]
    fn rejects_unsafe_patch_paths() {
        assert!(validate_safe_rel_path("../escape.rs").is_err());
        assert!(validate_safe_rel_path("a/../../escape.rs").is_err());
        assert!(validate_safe_rel_path("/etc/passwd").is_err());
        assert!(validate_safe_rel_path("").is_err());
        assert!(validate_safe_rel_path("library/core/src/hint.rs").is_ok());
    }

    #[test]
    fn failure_reports_helpful_diagnostic() {
        let patches = parse_unified_diff(SAMPLE_DIFF).unwrap();
        let err =
            apply_file_patch(&patches[0].path, "fn main() {}\n", &patches[0].hunks).unwrap_err();
        assert!(err.contains("library/core/src/hint.rs"));
        assert!(err.contains("target_arch = \"x86\""));
    }
}
