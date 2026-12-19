//! Real SMT-LIB2 dual-solver driver supporting Z3 5.5.0 and CVC5 1.5.0.
//!
//! Strict formal verification policy:
//! - Only an explicit `unsat` verdict from BOTH Z3 and CVC5 (`SolverKind::Both`) counts as a proof.
//! - `sat` extracts the concrete counterexample model and fails `prove_unsat`.
//! - `unknown`, timeouts, or solver errors always fail the obligation.
//! - `expect_sat` runs ALL requested solvers (including BOTH Z3 and CVC5 when `SolverKind::Both`)
//!   and requires every solver to return `sat` with a non-empty witness model.

use std::collections::{BTreeMap, BTreeSet};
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

#[derive(Debug, Clone)]
pub struct SatWitness {
    pub obligation: String,
    pub z3_model: Option<String>,
    pub cvc5_model: Option<String>,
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

/// Run a single SMT-LIB2 script (without trailing `(check-sat)` / `(get-model)`)
/// against a specific solver binary.
pub fn run_smt_single(
    kind: SolverKind,
    smt_body: &str,
    timeout_ms: u64,
    fetch_model_on_sat: bool,
) -> Result<(SmtStatus, String, Duration), String> {
    let (bin, args): (PathBuf, Vec<String>) = match kind {
        SolverKind::Z3 => (
            find_z3()?,
            vec![
                "-in".into(),
                "-smt2".into(),
                format!("-T:{}", timeout_ms.div_ceil(1000).max(1)),
            ],
        ),
        SolverKind::Cvc5 => {
            let mut cvc5_args = vec![
                "--lang=smt2".into(),
                "--produce-models".into(),
                format!("--tlimit={timeout_ms}"),
            ];
            if smt_body.contains("(set-logic QF_BV)\n") {
                cvc5_args.push("--bitblast=eager".into());
            }
            (find_cvc5()?, cvc5_args)
        }
        SolverKind::Both => {
            return Err("run_smt_single expects SolverKind::Z3 or SolverKind::Cvc5".into());
        }
    };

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
        _ => Err(format!(
            "{solver_tag} failed (exit {:?}):\nstdout: {stdout}\nstderr: {stderr}",
            output.status.code()
        )),
    }
}

/// Formally prove an SMT-LIB2 verification condition by showing its negation is `UNSAT`
/// across all requested solvers (BOTH Z3 and CVC5 when `SolverKind::Both`).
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
            SmtStatus::Unsat => solvers.push(tag),
            SmtStatus::Sat(_) => {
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
        "  [PROVED UNSAT] {:<54} solvers={:?} ({:.1}ms)",
        cert.obligation,
        cert.solvers,
        cert.elapsed.as_secs_f64() * 1000.0
    );
    Ok(cert)
}

/// Quiet dual-solver feasibility check used for sound infeasible-branch pruning:
/// returns `Ok(true)` if and only if EVERY requested solver (`Z3` AND `CVC5` when `SolverKind::Both`)
/// proves `smt_body` is `UNSAT`.
pub fn is_unsat_quiet(smt_body: &str, solver: SolverKind, timeout_ms: u64) -> Result<bool, String> {
    let kinds: &[SolverKind] = match solver {
        SolverKind::Z3 => &[SolverKind::Z3],
        SolverKind::Cvc5 => &[SolverKind::Cvc5],
        SolverKind::Both => &[SolverKind::Z3, SolverKind::Cvc5],
    };
    for &k in kinds {
        let (status, _, _) = run_smt_single(k, smt_body, timeout_ms, false)?;
        if !matches!(status, SmtStatus::Unsat) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Dual-solver mutation / non-vacuity check: verifies that an intentionally mutated obligation
/// returns `SAT` with a concrete counterexample model on EVERY requested solver (BOTH Z3 & CVC5).
pub fn expect_sat(
    obligation: &str,
    smt_body: &str,
    solver: SolverKind,
    timeout_ms: u64,
) -> Result<SatWitness, String> {
    let kinds: &[SolverKind] = match solver {
        SolverKind::Z3 => &[SolverKind::Z3],
        SolverKind::Cvc5 => &[SolverKind::Cvc5],
        SolverKind::Both => &[SolverKind::Z3, SolverKind::Cvc5],
    };

    let mut z3_model = None;
    let mut cvc5_model = None;
    let mut total_elapsed = Duration::ZERO;
    let mut tags = Vec::new();

    for &k in kinds {
        let (status, tag, elapsed) = run_smt_single(k, smt_body, timeout_ms, true)?;
        total_elapsed += elapsed;
        match status {
            SmtStatus::Sat(model) => {
                if model.trim().is_empty() {
                    return Err(format!(
                        "expect_sat '{obligation}' returned empty model from {tag}"
                    ));
                }
                tags.push(tag);
                match k {
                    SolverKind::Z3 => z3_model = Some(model),
                    SolverKind::Cvc5 => cvc5_model = Some(model),
                    SolverKind::Both => unreachable!(),
                }
            }
            SmtStatus::Unsat => {
                return Err(format!(
                    "VACUITY BUG in '{obligation}': expected SAT counterexample, but {tag} returned UNSAT!"
                ));
            }
            SmtStatus::Unknown(detail) => {
                return Err(format!(
                    "expect_sat '{obligation}' returned UNKNOWN from {tag}: {detail}"
                ));
            }
        }
    }

    eprintln!(
        "  [PROVED SAT  ] {:<54} solvers={:?} ({:.1}ms)",
        obligation,
        tags,
        total_elapsed.as_secs_f64() * 1000.0
    );
    Ok(SatWitness {
        obligation: obligation.to_string(),
        z3_model,
        cvc5_model,
        elapsed: total_elapsed,
    })
}

/// Lightweight SMT-LIB2 builder for bitvector, array, and IEEE-754 floating-point queries.
#[derive(Default, Clone)]
pub struct SmtBuilder {
    buf: String,
    counter: usize,
    declared_bvs: BTreeSet<String>,
    raw_decls: BTreeSet<String>,
    bv_widths: BTreeMap<String, u32>,
    lo16_of: BTreeMap<String, String>,
    hi16_of: BTreeMap<String, String>,
    ite8_of: BTreeMap<String, (String, String, String)>,
    bv8_consts: BTreeMap<String, BTreeSet<u8>>,
    bv16_consts: BTreeMap<String, BTreeSet<u16>>,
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
        self.declared_bvs.insert(name.to_string());
        self.bv_widths.insert(name.to_string(), bits);
        self.line(&format!("(declare-const {name} (_ BitVec {bits}))"));
    }

    pub fn ensure_bv_declared(&mut self, name: &str, bits: u32) {
        if self.declared_bvs.insert(name.to_string()) {
            self.bv_widths.insert(name.to_string(), bits);
            self.line(&format!("(declare-const {name} (_ BitVec {bits}))"));
        }
    }

    pub fn ensure_raw_decl(&mut self, key: &str, decl_line: &str) {
        if self.raw_decls.insert(key.to_string()) {
            self.line(decl_line);
        }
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
        self.bv_widths.insert(name.to_string(), bits);
        if bits == 8 {
            if let Some(parent) = expr
                .strip_prefix("((_ extract 7 0) ")
                .and_then(|s| s.strip_suffix(')'))
                && self.bv_widths.get(parent) == Some(&16)
            {
                self.lo16_of.insert(name.to_string(), parent.to_string());
            } else if let Some(parent) = expr
                .strip_prefix("((_ extract 15 8) ")
                .and_then(|s| s.strip_suffix(')'))
                && self.bv_widths.get(parent) == Some(&16)
            {
                self.hi16_of.insert(name.to_string(), parent.to_string());
            }
        }
        self.line(&format!("(define-fun {name} () (_ BitVec {bits}) {expr})"));
    }

    pub fn lo16_parent(&self, byte_sym: &str) -> Option<&str> {
        self.lo16_of.get(byte_sym).map(String::as_str)
    }

    pub fn hi16_parent(&self, byte_sym: &str) -> Option<&str> {
        self.hi16_of.get(byte_sym).map(String::as_str)
    }

    pub fn record_bv8_ite(&mut self, name: &str, cond: &str, t_sym: &str, e_sym: &str) {
        self.ite8_of.insert(
            name.to_string(),
            (cond.to_string(), t_sym.to_string(), e_sym.to_string()),
        );
    }

    pub fn bv8_ite_parts(&self, byte_sym: &str) -> Option<(&str, &str, &str)> {
        self.ite8_of
            .get(byte_sym)
            .map(|(c, t, e)| (c.as_str(), t.as_str(), e.as_str()))
    }

    pub fn record_bv8_consts(&mut self, sym: &str, set: BTreeSet<u8>) {
        if set.len() <= 16 {
            self.bv8_consts.insert(sym.to_string(), set);
        }
    }

    pub fn get_bv8_consts(&self, sym: &str) -> Option<&BTreeSet<u8>> {
        self.bv8_consts.get(sym)
    }

    pub fn record_bv16_consts(&mut self, sym: &str, set: BTreeSet<u16>) {
        if set.len() <= 16 {
            self.bv16_consts.insert(sym.to_string(), set);
        }
    }

    pub fn get_bv16_consts(&self, sym: &str) -> Option<&BTreeSet<u16>> {
        self.bv16_consts.get(sym)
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
