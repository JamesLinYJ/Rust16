//! MIR backend verification fixture: chained place projections, &Option/&Result match,
//! Subslice, from_end ConstantIndex, copy_from_slice, >4B by-value args & returns, CopyForDeref.
#![no_std]
#![no_main]

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

fn write_str(s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        unsafe {
            putch(u16::from(s[i]));
        }
        i += 1;
    }
}

fn fail(code: u16) -> u16 {
    write_str(b"FAIL ");
    unsafe {
        putch(48 + (code % 10));
    }
    write_str(b"\r\n");
    code
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Inner {
    a: u8,
    b: u32,
    arr: [u16; 3],
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Outer {
    tag: u16,
    inner: Inner,
}

#[inline(never)]
fn chained_read_write(
    items: &mut [Outer],
    grid: &mut [[u16; 4]; 3],
    i: usize,
    r: usize,
    c: usize,
) -> u32 {
    items[i].inner.arr[2] += 10;
    grid[r][c] ^= 0x00ff;
    u32::from(items[i].tag)
        + u32::from(items[i].inner.a)
        + items[i].inner.b
        + u32::from(items[i].inner.arr[2])
        + u32::from(grid[r][c])
}

#[inline(never)]
fn match_ref_option_and_result(opt: &mut Option<Inner>, res: &Result<Outer, u32>) -> u32 {
    let mut sum = 0u32;
    if let Some(inner) = opt {
        inner.b += 7;
        sum += inner.b + u32::from(inner.arr[1]);
    }
    match res {
        Ok(o) => sum += o.inner.b + u32::from(o.tag),
        Err(e) => sum += *e * 2,
    }
    sum
}

#[inline(never)]
fn subslice_and_from_end(slice: &[u16]) -> (u16, u16, u16, usize) {
    match slice {
        [first, mid @ .., penult, last] => {
            let mid_sum = mid.iter().copied().fold(0u16, |acc, v| acc.wrapping_add(v));
            (*first, mid_sum, penult.wrapping_add(*last), mid.len())
        }
        _ => (0, 0, 0, 99),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Big12 {
    a: u32,
    b: u32,
    c: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Big6 {
    x: u16,
    y: u16,
    z: u16,
}

#[inline(never)]
fn combine_large_by_value(p: Big12, q: Big6, r: Big12) -> Big12 {
    Big12 {
        a: p.a + u32::from(q.x) + r.a,
        b: p.b + u32::from(q.y) + r.b,
        c: p.c + u32::from(q.z) + r.c,
    }
}

#[inline(never)]
fn double_deref(rr: &&Outer) -> u32 {
    rr.inner.b + u32::from(rr.inner.arr[0])
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    // 1. Chained projections (arr[i].inner.arr[2], grid[r][c])
    let mut items = [
        Outer {
            tag: 1,
            inner: Inner {
                a: 2,
                b: 100,
                arr: [10, 20, 30],
            },
        },
        Outer {
            tag: 5,
            inner: Inner {
                a: 9,
                b: 500,
                arr: [11, 22, 33],
            },
        },
    ];
    let mut grid = [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 0x1200, 12]];
    let v1 = chained_read_write(&mut items, &mut grid, 1, 2, 2);
    if v1 != (5 + 9 + 500 + 43 + 0x12ff) || items[1].inner.arr[2] != 43 || grid[2][2] != 0x12ff {
        return fail(1);
    }

    // 2. &mut Option<T> & &Result<T, E> (Deref + Downcast + Discriminant + SetDiscriminant)
    let mut opt = Some(Inner {
        a: 1,
        b: 40,
        arr: [3, 4, 5],
    });
    let res_ok: Result<Outer, u32> = Ok(items[0]);
    let res_err: Result<Outer, u32> = Err(77);
    let r1 = match_ref_option_and_result(&mut opt, &res_ok);
    if r1 != (47 + 4 + 100 + 1) {
        return fail(2);
    }
    let mut none_opt: Option<Inner> = None;
    let r2 = match_ref_option_and_result(&mut none_opt, &res_err);
    if r2 != 154 {
        return fail(3);
    }
    // SetDiscriminant transition None -> Some -> None
    none_opt = Some(Inner {
        a: 7,
        b: 8,
        arr: [1, 2, 3],
    });
    if none_opt.is_none() {
        return fail(4);
    }
    none_opt = None;
    if none_opt.is_some() {
        return fail(4);
    }

    // 3. Subslice + from_end ConstantIndex
    let nums = [10u16, 20, 30, 40, 50, 60];
    let (first, mid_sum, end_sum, mid_len) = subslice_and_from_end(&nums);
    if first != 10 || mid_sum != (20 + 30 + 40) || end_sum != (50 + 60) || mid_len != 3 {
        return fail(5);
    }

    // 4. copy_from_slice + overlapping copy_within
    let mut buf = [0u8; 8];
    buf.copy_from_slice(&[1, 2, 3, 4, 5, 6, 7, 8]);
    buf.copy_within(0..5, 2); // forward overlap: [1, 2, 1, 2, 3, 4, 5, 8]
    if buf != [1, 2, 1, 2, 3, 4, 5, 8] {
        return fail(6);
    }
    buf.copy_within(3..7, 1); // backward overlap: [1, 2, 3, 4, 5, 4, 5, 8]
    if buf != [1, 2, 3, 4, 5, 4, 5, 8] {
        return fail(6);
    }

    // 5. Large (>4B) by-value args & return
    let out = combine_large_by_value(
        Big12 {
            a: 100_000,
            b: 200_000,
            c: 300_000,
        },
        Big6 { x: 1, y: 2, z: 3 },
        Big12 {
            a: 10,
            b: 20,
            c: 30,
        },
    );
    if out
        != (Big12 {
            a: 100_011,
            b: 200_022,
            c: 300_033,
        })
    {
        return fail(7);
    }

    // 6. Double Deref / CopyForDeref
    let r_outer = &items[1];
    if double_deref(&r_outer) != 511 {
        return fail(8);
    }

    write_str(b"PROJ PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_str(b"PROJ PANIC\r\n");
    loop {}
}
