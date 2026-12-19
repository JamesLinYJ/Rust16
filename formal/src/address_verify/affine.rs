//! Check every emitted index-scaling template as an affine map over
//! Z/(2^16). Component 0..7 is the coefficient of the original GP
//! register, 8 is the stack input, 9 the constant. No flag reads,
//! memory writes, address-size overrides or 32-bit operands are accepted.
use super::address::{self, Index};
use rust16::machine::Segment;

#[derive(Clone, Copy, Eq, PartialEq, Debug)]
struct Value([u16; 10]);

impl Value {
    fn basis(i: usize) -> Self {
        let mut a = [0; 10];
        a[i] = 1;
        Self(a)
    }
    fn times(self, n: u16) -> Self {
        Self(self.0.map(|x| x.wrapping_mul(n)))
    }
    fn plus(self, b: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i].wrapping_add(b.0[i])))
    }
    fn product(self, b: Self) -> Option<Self> {
        if self.0[..9] == [0; 9] {
            Some(b.times(self.0[9]))
        } else if b.0[..9] == [0; 9] {
            Some(self.times(b.0[9]))
        } else {
            None
        }
    }
}

struct Code<'a>(&'a [u8]);
impl Code<'_> {
    fn byte(&mut self) -> Option<u8> {
        let (&b, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(b)
    }
    fn word(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes([self.byte()?, self.byte()?]))
    }
    fn read(&mut self, regs: &[Option<Value>; 8], arg: Index, modrm: u8) -> Option<Value> {
        let d = match modrm & 0xc7 {
            0xc0..=0xc7 => return regs[(modrm & 7) as usize],
            0x46 => i16::from(self.byte()? as i8),
            0x86 => self.word()? as i16,
            _ => return None,
        };
        // BP addressing defaults to SS. Exactly one read-only input
        // word is modeled, even if the same slot is read twice.
        (regs[5] == Some(Value::basis(5)) && arg == Index::Stack(d)).then(|| Value::basis(8))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Job {
    Pointer,
    Load,
    Store,
}
fn check(bytes: &[u8], arg: Index, n: u16, cpu: u16, job: Job) -> Option<()> {
    let mut code = Code(bytes);
    let initial: [Option<Value>; 8] = std::array::from_fn(|r| Some(Value::basis(r)));
    let mut regs = initial;
    while !code.0.is_empty() {
        let op = code.byte()?;
        match op {
            0x91 => regs.swap(0, 1),
            0xb8..=0xbf => regs[(op & 7) as usize] = Some(Value::basis(9).times(code.word()?)),
            0xb1 if cpu < 186 => {
                let k = code.byte()?;
                if k >= 16 || code.word()? != 0xe2d3 {
                    return None;
                }
                regs[1] = None; // partial write invalidates the full CX value
                regs[2] = Some(regs[2]?.times(1 << k));
            }
            _ => {
                let m = code.byte()?;
                let field = ((m >> 3) & 7) as usize;
                let rm = (m & 7) as usize;
                match op {
                    0x89 if m >= 0xc0 => regs[rm] = Some(regs[field]?),
                    0x8b => regs[field] = Some(code.read(&regs, arg, m)?),
                    0x01 | 0x29 if m >= 0xc0 => {
                        let rhs = regs[field]?.times(if op == 1 { 1 } else { u16::MAX });
                        regs[rm] = Some(regs[rm]?.plus(rhs));
                    }
                    0x03 => regs[field] = Some(regs[field]?.plus(code.read(&regs, arg, m)?)),
                    0xd1 | 0xc1 if m & 0xf8 == 0xe0 => {
                        let k = if op == 0xd1 {
                            1
                        } else if cpu >= 186 {
                            code.byte()?
                        } else {
                            return None;
                        };
                        if k >= 16 {
                            return None;
                        }
                        regs[rm] = Some(regs[rm]?.times(1 << k));
                    }
                    0x69 | 0x6b if cpu >= 186 => {
                        let src = code.read(&regs, arg, m)?;
                        let factor = if op == 0x69 {
                            code.word()?
                        } else {
                            code.byte()? as i8 as i16 as u16
                        };
                        regs[field] = Some(src.times(factor));
                    }
                    0xf7 if field == 4 => {
                        let src = code.read(&regs, arg, m)?;
                        regs[0] = Some(regs[0]?.product(src)?);
                        regs[2] = None; // high half need not be affine
                    }
                    _ => return None,
                }
            }
        }
    }
    let index = Value::basis(match arg {
        Index::Stack(_) => 8,
        Index::Cx => 1,
        Index::Si => 6,
        Index::Di => 7,
    });
    let dst = if job == Job::Pointer { 0 } else { 3 };
    if regs[dst] != Some(Value::basis(dst).plus(index.times(n))) {
        return None;
    }
    for i in 0..8 {
        if i != dst
            && !(job == Job::Pointer && matches!(i, 1 | 2))
            && !(job == Job::Load && i == 0)
            && regs[i] != initial[i]
        {
            return None;
        }
    }
    Some(())
}

pub(super) fn verify() -> Result<(), String> {
    use Index::*;
    let mut out = Segment::default();
    let mut count = [0usize; 3];
    let mut rejected = 0;
    for cpu in [86, 186, 286, 386] {
        for arg in [Stack(-128), Stack(128), Cx, Si, Di] {
            for n in 0..=u16::MAX {
                let validate = |bytes: &[u8], job| {
                    check(bytes, arg, n, cpu, job)
                        .ok_or_else(|| format!("{job:?} {cpu} {arg:?} x {n}: {bytes:x?}"))
                };
                for speed in [false, true] {
                    out.bytes.clear();
                    address::pointer_offset(&mut out, arg, n, cpu, speed);
                    validate(&out.bytes, Job::Pointer)?;
                    count[0] += 1;
                }
                out.bytes.clear();
                let ok = address::before_load(&mut out, arg, n, cpu);
                if ok != (cpu >= 186 || matches!(n, 0..=4 | 8 | 16))
                    || (!ok && !out.bytes.is_empty())
                {
                    return Err(format!("unsafe fallback {cpu} {arg:?} x {n}"));
                }
                if ok {
                    validate(&out.bytes, Job::Load)?;
                    count[1] += 1;
                } else {
                    rejected += 1;
                }
            }
        }
    }
    for off in i16::MIN..=i16::MAX {
        out.bytes.clear();
        address::add_private_word_index(&mut out, off);
        check(&out.bytes, Stack(off), 2, 86, Job::Store)
            .ok_or_else(|| format!("stack index {off}"))?;
        count[2] += 1;
    }
    // Wrong sign extension, source, width, segment and high-half writes.
    for (bad, job, arg, n, cpu) in [
        (
            &[0x6b, 0xce, 0x80, 0x01, 0xc8][..],
            Job::Pointer,
            Si,
            128,
            186,
        ),
        (&[0x01, 0xf8], Job::Pointer, Si, 1, 86),
        (&[0x66, 0x01, 0xf0], Job::Pointer, Si, 1, 386),
        (&[0x3e, 0x03, 0x5e, 4], Job::Store, Stack(4), 1, 86),
        (&[0x89, 0xc2, 0x01, 0xf3], Job::Load, Si, 1, 86),
        (&[0x6b, 0xce, 5, 0x01, 0xc8], Job::Pointer, Si, 5, 86),
    ] {
        if check(bad, arg, n, cpu, job).is_some() {
            return Err(format!("missed affine mutation {bad:x?}"));
        }
    }
    if count != [2_621_440, 983_075, 65_536] || rejected != 327_645 {
        return Err(format!("incomplete enumeration {count:?}"));
    }
    eprintln!(
        "AFFINE pointers={} loads={} stores={} guarded fallbacks={rejected}",
        count[0], count[1], count[2]
    );
    Ok(())
}
