//! Real SMT-LIB2 solver driver supporting Z3 and CVC5 (with optional dual-solver cross-checking).
//!
//! Strict integrity policy:
//! - Only an explicit `unsat` verdict from a real SMT solver counts as a formal proof.
//! - `sat` returns the solver's concrete counterexample model and FAILS the obligation.
//! - `unknown`, timeouts, or solver errors ALWAYS FAIL the obligation.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverKind {
    Z3,
    Cvc5,
    /// Cross-check the exact same SMT-LIB2 obligation with BOTH Z3 and CVC5.
    Both,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtStatus {
    Unsat,
    Sat(String),
    Unknown(String),
}

#[derive(Debug, Clone)]
pub struct ProofCert {
    pub obligation: String,
    pub solvers: Vec<String>,
    pub elapsed: Duration,
}

/// Locate the Z3 binary (`Z3_PATH`, local Programs dir, or `PATH`).
pub fn find_z3() -> Result<PathBuf, String> {
    if let Ok(p) = std::env::var("Z3_PATH") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    if let Some(dir) = std::env::var_os("ProgramFiles") {
        let pb = PathBuf::from(dir).join("Z3").join("bin").join("z3.exe");
        if pb.is_file() {
            return Ok(pb);
        }
    }
    if let Ok(local) = std::env::var("LOCALAPPDATA") {
        let pb = Path::new(&local)
            .join("Programs")
            .join("Z3")
            .join("bin")
            .join("z3.exe");
        if pb.is_file() {
            return Ok(pb);
        }
    }
    if which_exists("z3") {
        return Ok(PathBuf::from("z3"));
    }
    Err(
        "Z3 solver not found (expected Z3_PATH or %LOCALAPPDATA%\\Programs\\Z3\\bin\\z3.exe)"
            .into(),
    )
}

/// Locate the CVC5 binary (`CVC5_PATH`, local Programs dir, or `PATH`).
pub fn find_cvc5() -> Result<PathBuf, String> {
    if let Ok(p) = std::env::var("CVC5_PATH") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Ok(pb);
        }
    }
    if let Some(dir) = std::env::var_os("ProgramFiles") {
        let pb = PathBuf::from(dir).join("CVC5").join("bin").join("cvc5.exe");
        if pb.is_file() {
            return Ok(pb);
        }
    }
    if let Ok(local) = std::env::var("LOCALAPPDATA") {
        let pb = Path::new(&local)
            .join("Programs")
            .join("CVC5")
            .join("bin")
            .join("cvc5.exe");
        if pb.is_file() {
            return Ok(pb);
        }
    }
    if which_exists("cvc5") {
        return Ok(PathBuf::from("cvc5"));
    }
    Err("CVC5 solver not found (expected CVC5_PATH or %LOCALAPPDATA%\\Programs\\CVC5\\bin\\cvc5.exe)".into())
}

fn which_exists(cmd: &str) -> bool {
    Command::new(cmd)
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

pub fn solver_version(bin: &Path) -> Result<String, String> {
    let out = Command::new(bin)
        .arg("--version")
        .output()
        .map_err(|e| format!("failed to run {}: {e}", bin.display()))?;
    let text = String::from_utf8_lossy(&out.stdout);
    Ok(text.lines().next().unwrap_or("").trim().to_string())
}

/// Run a single SMT-LIB2 script (without trailing `(check-sat)` / `(get-model)` — this function appends them)
/// against a specific solver binary.
pub fn run_smt_single(
    kind: SolverKind,
    smt_body: &str,
    timeout_ms: u64,
    fetch_model_on_sat: bool,
) -> Result<(SmtStatus, String, Duration), String> {
    let (bin, mut args): (PathBuf, Vec<String>) = match kind {
        SolverKind::Z3 => (
            find_z3()?,
            vec![
                "-in".into(),
                "-smt2".into(),
                format!("-T:{}", timeout_ms.div_ceil(1000).max(1)),
            ],
        ),
        SolverKind::Cvc5 => (
            find_cvc5()?,
            vec![
                "--lang=smt2".into(),
                "--produce-models".into(),
                format!("--tlimit={timeout_ms}"),
            ],
        ),
        SolverKind::Both => {
            return Err("run_smt_single expects SolverKind::Z3 or SolverKind::Cvc5".into());
        }
    };

    // For pure fixed-width queries, bit-blast the whole data path at
    // once. Lazy theory search can otherwise spend minutes on a chain
    // of shifts and carries. Keep default handling for arrays and FP.
    if kind == SolverKind::Cvc5 && smt_body.starts_with("(set-logic QF_BV)\n") {
        args.push("--bitblast=eager".into());
    }
    let mut script = String::with_capacity(smt_body.len() + 128);
    if fetch_model_on_sat && kind == SolverKind::Z3 && !smt_body.contains("produce-models") {
        script.push_str("(set-option :produce-models true)\n");
    }
    script.push_str(smt_body);
    if !script.ends_with('\n') {
        script.push('\n');
    }
    script.push_str("(check-sat)\n");
    if fetch_model_on_sat {
        script.push_str("(get-model)\n");
    }

    let t0 = Instant::now();
    let mut child = Command::new(&bin)
        .args(&args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn {}: {e}", bin.display()))?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(script.as_bytes())
            .map_err(|e| format!("failed writing SMT-LIB2 to {}: {e}", bin.display()))?;
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting for {}: {e}", bin.display()))?;
    let elapsed = t0.elapsed();

    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();

    // Scan stdout for any SMT-LIB2 `(error ...)` before trusting a verdict.
    // Note: when `fetch_model_on_sat` is true and the solver returns `unsat`, a subsequent
    // `(get-model)` may emit an error AFTER the `unsat` line — so only treat errors BEFORE
    // or INSTEAD OF a valid verdict as fatal.
    let mut lines = stdout.lines().map(str::trim).filter(|l| !l.is_empty());
    let first = lines.next().unwrap_or("");
    let solver_tag = match kind {
        SolverKind::Z3 => "z3".to_string(),
        SolverKind::Cvc5 => "cvc5".to_string(),
        SolverKind::Both => unreachable!(),
    };

    if first.starts_with("(error") || (!fetch_model_on_sat && stdout.contains("(error ")) {
        return Err(format!(
            "{solver_tag} SMT-LIB2 error (exit {:?}):\nstdout: {stdout}\nstderr: {stderr}",
            output.status.code()
        ));
    }

    match first {
        "unsat" => Ok((SmtStatus::Unsat, solver_tag, elapsed)),
        "sat" => {
            let model: Vec<&str> = lines.collect();
            Ok((SmtStatus::Sat(model.join("\n")), solver_tag, elapsed))
        }
        "unknown" | "timeout" => {
            let detail = format!("stdout={stdout} stderr={stderr}");
            Ok((SmtStatus::Unknown(detail), solver_tag, elapsed))
        }
        _ => {
            // Note: when (get-model) runs after unsat, some solvers emit an error on stdout/stderr
            // AFTER printing "unsat" on line 1; that's handled by the "unsat" arm above.
            Err(format!(
                "{solver_tag} failed (exit {:?}):\nstdout: {stdout}\nstderr: {stderr}",
                output.status.code()
            ))
        }
    }
}

/// Formally prove an SMT-LIB2 verification condition by showing its negation is `UNSAT`.
///
/// If `solver == SolverKind::Both`, runs BOTH Z3 and CVC5 independently and requires
/// both to return `unsat`.
pub fn prove_unsat(
    obligation: &str,
    smt_body: &str,
    solver: SolverKind,
    timeout_ms: u64,
) -> Result<ProofCert, String> {
    let kinds: &[SolverKind] = match solver {
        SolverKind::Z3 => &[SolverKind::Z3],
        SolverKind::Cvc5 => &[SolverKind::Cvc5],
        SolverKind::Both => &[SolverKind::Z3, SolverKind::Cvc5],
    };

    let mut solvers = Vec::new();
    let mut total_elapsed = Duration::ZERO;

    for &k in kinds {
        let (status, tag, elapsed) = run_smt_single(k, smt_body, timeout_ms, false)?;
        total_elapsed += elapsed;
        match status {
            SmtStatus::Unsat => {
                solvers.push(tag);
            }
            SmtStatus::Sat(_) => {
                // Re-run with model extraction so the counterexample is reported clearly.
                let model = match run_smt_single(k, smt_body, timeout_ms, true) {
                    Ok((SmtStatus::Sat(m), _, _)) => m,
                    _ => "<model unavailable>".into(),
                };
                return Err(format!(
                    "COUNTEREXAMPLE FOUND for '{obligation}' ({tag} returned SAT):\n{model}"
                ));
            }
            SmtStatus::Unknown(detail) => {
                return Err(format!(
                    "INCONCLUSIVE proof for '{obligation}' ({tag} returned UNKNOWN): {detail}"
                ));
            }
        }
    }

    let cert = ProofCert {
        obligation: obligation.to_string(),
        solvers,
        elapsed: total_elapsed,
    };
    eprintln!(
        "  [PROVED UNSAT] {:<48} solvers={:?} ({:.1}ms)",
        cert.obligation,
        cert.solvers,
        cert.elapsed.as_secs_f64() * 1000.0
    );
    Ok(cert)
}

/// Negative / non-vacuity check: verify that a satisfiable query (e.g., an intentionally
/// injected bug or consistency check of preconditions) genuinely returns `SAT` with a model.
pub fn expect_sat(
    obligation: &str,
    smt_body: &str,
    solver: SolverKind,
    timeout_ms: u64,
) -> Result<String, String> {
    let k = match solver {
        SolverKind::Cvc5 => SolverKind::Cvc5,
        SolverKind::Z3 | SolverKind::Both => SolverKind::Z3,
    };
    let (status, tag, _) = run_smt_single(k, smt_body, timeout_ms, true)?;
    match status {
        SmtStatus::Sat(model) => Ok(model),
        SmtStatus::Unsat => Err(format!(
            "VACUITY BUG in '{obligation}': expected SAT (reachable/buggy witness), but {tag} returned UNSAT!"
        )),
        SmtStatus::Unknown(detail) => Err(format!(
            "expect_sat '{obligation}' returned UNKNOWN from {tag}: {detail}"
        )),
    }
}

/// Dual-solver non-vacuity certificate: verifies that an explicit invariant predicate
/// `Inv(s)` is genuinely satisfiable (`∃ s, Inv(s)`) across ALL requested solvers (Z3 + CVC5).
pub fn prove_non_vacuous(
    obligation: &str,
    smt_body: &str,
    solver: SolverKind,
    timeout_ms: u64,
) -> Result<ProofCert, String> {
    let kinds: &[SolverKind] = match solver {
        SolverKind::Z3 => &[SolverKind::Z3],
        SolverKind::Cvc5 => &[SolverKind::Cvc5],
        SolverKind::Both => &[SolverKind::Z3, SolverKind::Cvc5],
    };
    let mut solvers = Vec::new();
    let mut total_elapsed = Duration::ZERO;
    for &k in kinds {
        let (status, tag, elapsed) = run_smt_single(k, smt_body, timeout_ms, false)?;
        total_elapsed += elapsed;
        match status {
            SmtStatus::Sat(_) => solvers.push(tag),
            SmtStatus::Unsat => {
                return Err(format!(
                    "VACUITY BUG for '{obligation}': invariant is UNSATISFIABLE ({tag} returned UNSAT)!"
                ));
            }
            SmtStatus::Unknown(detail) => {
                return Err(format!(
                    "INCONCLUSIVE non-vacuity check for '{obligation}' ({tag} returned UNKNOWN): {detail}"
                ));
            }
        }
    }
    let cert = ProofCert {
        obligation: obligation.to_string(),
        solvers,
        elapsed: total_elapsed,
    };
    eprintln!(
        "  [PROVED SAT  ] {:<48} solvers={:?} ({:.1}ms)",
        cert.obligation,
        cert.solvers,
        cert.elapsed.as_secs_f64() * 1000.0
    );
    Ok(cert)
}

/// Lightweight SMT-LIB2 builder for bitvector, array, and IEEE-754 floating-point queries.
#[derive(Default, Clone)]
pub struct SmtBuilder {
    buf: String,
    counter: usize,
    // A fresh word made from two bytes can retain a known half even
    // when the other is symbolic. Entries live only within this query.
    pub(crate) word_parts: std::collections::BTreeMap<String, [Option<u8>; 2]>,
}

impl SmtBuilder {
    pub fn new(logic: &str) -> Self {
        let mut s = Self::default();
        s.line(&format!("(set-logic {logic})"));
        s
    }

    pub fn fresh(&mut self, prefix: &str) -> String {
        let id = self.counter;
        self.counter += 1;
        format!("{prefix}_{id}")
    }

    pub fn line(&mut self, s: &str) {
        self.buf.push_str(s);
        self.buf.push('\n');
    }

    pub fn declare_bv(&mut self, name: &str, bits: u32) {
        self.line(&format!("(declare-const {name} (_ BitVec {bits}))"));
    }

    pub fn declare_bool(&mut self, name: &str) {
        self.line(&format!("(declare-const {name} Bool)"));
    }

    pub fn declare_mem16(&mut self, name: &str) {
        self.line(&format!(
            "(declare-const {name} (Array (_ BitVec 16) (_ BitVec 8)))"
        ));
    }

    pub fn define_bv(&mut self, name: &str, bits: u32, expr: &str) {
        self.line(&format!("(define-fun {name} () (_ BitVec {bits}) {expr})"));
    }

    pub fn define_bool(&mut self, name: &str, expr: &str) {
        self.line(&format!("(define-fun {name} () Bool {expr})"));
    }

    pub fn define_mem16(&mut self, name: &str, expr: &str) {
        self.line(&format!(
            "(define-fun {name} () (Array (_ BitVec 16) (_ BitVec 8)) {expr})"
        ));
    }

    pub fn assert(&mut self, expr: &str) {
        self.line(&format!("(assert {expr})"));
    }

    pub fn finish(self) -> String {
        self.buf
    }

    pub fn as_str(&self) -> &str {
        &self.buf
    }
}

/// Format an unsigned integer as an SMT-LIB2 bitvector literal `(_ bvN W)` or `#x...`.
pub fn bv_lit(val: u128, bits: u32) -> String {
    let mask = if bits >= 128 {
        u128::MAX
    } else {
        (1u128 << bits) - 1
    };
    let v = val & mask;
    match bits {
        8 => format!("#x{:02x}", v as u8),
        16 => format!("#x{:04x}", v as u16),
        32 => format!("#x{:08x}", v as u32),
        64 => format!("#x{:016x}", v as u64),
        128 => format!("#x{:032x}", v),
        _ => format!("(_ bv{v} {bits})"),
    }
}
