//! Full-Rust verification fixture: `async fn`, `.await`, custom yielding `Future`,
//! `Pin<&mut dyn Future<Output = u32>>`, and `Drop` across `.await` suspension points.
#![no_std]
#![no_main]

use core::future::Future;
use core::pin::{Pin, pin};
use core::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

fn write_bytes(s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        unsafe {
            putch(u16::from(s[i]));
        }
        i += 1;
    }
}

fn fail(code: u16) -> u16 {
    write_bytes(b"ASYNC FAIL ");
    unsafe {
        putch(48 + (code % 10));
    }
    write_bytes(b"\r\n");
    code
}

static mut LOG: [u8; 16] = [0u8; 16];
static mut LOG_LEN: usize = 0;

fn push_log(v: u8) {
    unsafe {
        let len_p = &raw mut LOG_LEN;
        let idx = *len_p;
        if idx < 16 {
            (*(&raw mut LOG))[idx] = v;
            *len_p = idx + 1;
        }
    }
}

fn noop_waker() -> Waker {
    fn clone(_: *const ()) -> RawWaker {
        RawWaker::new(core::ptr::null(), &VTABLE)
    }
    fn noop(_: *const ()) {}
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
    unsafe { Waker::from_raw(RawWaker::new(core::ptr::null(), &VTABLE)) }
}

struct Countdown {
    remaining: u8,
    result: u32,
}

impl Future for Countdown {
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u32> {
        if self.remaining == 0 {
            Poll::Ready(self.result)
        } else {
            self.remaining -= 1;
            Poll::Pending
        }
    }
}

struct AsyncGuard(u8);

impl Drop for AsyncGuard {
    fn drop(&mut self) {
        push_log(self.0);
    }
}

async fn inner_step(base: u32) -> u32 {
    let _g = AsyncGuard(2);
    let a = Countdown {
        remaining: 2,
        result: base + 10,
    }
    .await;
    let b = Countdown {
        remaining: 1,
        result: a * 3,
    }
    .await;
    b + 5
}

async fn outer_workflow(seed: u32) -> u32 {
    let _outer_guard = AsyncGuard(1);
    push_log(10);
    let first = inner_step(seed).await; // ((seed+10)*3)+5 ; inner guard drops (2)
    push_log(20);
    let second = Countdown {
        remaining: 2,
        result: first + 100,
    }
    .await;
    push_log(30);
    second // outer guard drops (1)
}

#[inline(never)]
fn poll_dyn_to_completion(mut fut: Pin<&mut dyn Future<Output = u32>>) -> (u32, u16) {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);
    let mut polls = 0u16;
    loop {
        polls += 1;
        match fut.as_mut().poll(&mut cx) {
            Poll::Ready(val) => return (val, polls),
            Poll::Pending => {
                if polls > 32 {
                    return (0, polls);
                }
            }
        }
    }
}

async fn cancelled_future() -> u32 {
    let _held = AsyncGuard(9);
    let x = Countdown {
        remaining: 5,
        result: 77,
    }
    .await;
    x
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    // 1. Full nested async fn + .await polled through Pin<&mut dyn Future<Output = u32>>
    let fut = pin!(outer_workflow(4)); // ((4+10)*3)+5 + 100 = 47 + 100 = 147
    let dyn_fut: Pin<&mut dyn Future<Output = u32>> = fut;
    let (val, polls) = poll_dyn_to_completion(dyn_fut);
    if val != 147 {
        return fail(1);
    }
    // Countdown yields: 2 + 1 + 2 = 5 Pending polls + 1 final Ready poll = 6 polls
    if polls != 6 {
        return fail(2);
    }

    // 2. Drop a suspended future mid-await: must drop AsyncGuard(9)!
    {
        let waker = noop_waker();
        let mut cx = Context::from_waker(&waker);
        let mut cf = pin!(cancelled_future());
        let first_poll = cf.as_mut().poll(&mut cx);
        if !matches!(first_poll, Poll::Pending) {
            return fail(3);
        }
        // `cf` drops right here while suspended at `.await`, running AsyncGuard(9)::drop!
    }

    // Expected log: 10 (outer start), 2 (inner guard drop), 20, 30, 1 (outer guard drop), 9 (cancelled drop)
    unsafe {
        let len = *(&raw const LOG_LEN);
        let log = core::ptr::read(&raw const LOG);
        if len != 6 || log[..6] != [10, 2, 20, 30, 1, 9] {
            return fail(4);
        }
    }

    write_bytes(b"ASYNC PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"ASYNC PANIC\r\n");
    loop {}
}
