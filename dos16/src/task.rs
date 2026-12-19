//! Minimal single-threaded `Future` executor for `async fn` / `.await` on 16-bit DOS.

use core::future::Future;
use core::pin::{Pin, pin};
use core::ptr;
use core::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

static NOOP_WAKER_VTABLE: RawWakerVTable = RawWakerVTable::new(
    |data| RawWaker::new(data, &NOOP_WAKER_VTABLE),
    |_| {},
    |_| {},
    |_| {},
);

/// Construct a zero-allocation no-op [`Waker`] suitable for single-threaded cooperative polling.
pub fn noop_waker() -> Waker {
    let raw = RawWaker::new(ptr::null(), &NOOP_WAKER_VTABLE);
    unsafe { Waker::from_raw(raw) }
}

/// Poll a pinned future exactly once using [`noop_waker`].
pub fn poll_once<F: Future + ?Sized>(future: Pin<&mut F>) -> Poll<F::Output> {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);
    future.poll(&mut cx)
}

/// Drive `future` to completion on the current DOS thread by polling until [`Poll::Ready`].
pub fn block_on<F: Future>(future: F) -> F::Output {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);
    let mut pinned = pin!(future);
    loop {
        if let Poll::Ready(output) = pinned.as_mut().poll(&mut cx) {
            return output;
        }
    }
}

/// Drive `future` for at most `max_polls` iterations, returning `None` if still pending.
pub fn block_on_bounded<F: Future>(future: F, max_polls: usize) -> Option<F::Output> {
    let waker = noop_waker();
    let mut cx = Context::from_waker(&waker);
    let mut pinned = pin!(future);
    let mut polls = 0usize;
    while polls < max_polls {
        if let Poll::Ready(output) = pinned.as_mut().poll(&mut cx) {
            return Some(output);
        }
        polls += 1;
    }
    None
}

/// A cooperative future that returns [`Poll::Pending`] once, then [`Poll::Ready`].
pub struct YieldOnce {
    yielded: bool,
}

impl Future for YieldOnce {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        if self.yielded {
            Poll::Ready(())
        } else {
            self.yielded = true;
            cx.waker().wake_by_ref();
            Poll::Pending
        }
    }
}

/// Yield control back to the executor once before resuming.
#[inline]
pub const fn yield_now() -> YieldOnce {
    YieldOnce { yielded: false }
}
