#![no_std]

use core::cell::UnsafeCell;
use core::ffi::{c_char, c_int, c_void};
use core::fmt::{self, Write};
use core::ptr;
use protocol_api::{Action, Event, NodeId, NodeSet, Protocol, TimerId, MAX_PACKET_LEN};

pub type Receive = extern "C" fn(c_char, *const u8, usize);
pub type Timer = extern "C" fn(*mut c_void);

#[repr(C)]
struct Config {
    channel: u8,
    rssi_threshold: i8,
    on_recv: Receive,
}

extern "C" {
    fn wisim_begin(config: *const Config) -> c_int;
    fn wisim_self() -> c_char;
    fn wisim_broadcast(bytes: *const u8, len: usize) -> c_int;
    fn wisim_unicast(to: c_char, bytes: *const u8, len: usize) -> c_int;
    fn wisim_schedule(delay_ms: u32, callback: Timer, context: *mut c_void) -> c_int;
    fn wisim_rust_log(bytes: *const u8, len: usize);
    fn wisim_rust_peers(out: *mut u8, cap: usize) -> usize;
    fn esp_random() -> u32;
    fn esp_timer_get_time() -> i64;
}

fn now_ms() -> u64 {
    u64::try_from(unsafe { esp_timer_get_time() }).unwrap_or_default() / 1000
}

/// Start the C dispatcher and enqueue initialization on that dispatcher.
///
/// # Safety
/// Call this once per boot, from the ESP-IDF application entry point.
pub unsafe fn start(channel: u8, rssi_threshold: i8, receive: Receive, initialize: Timer) {
    let config = Config {
        channel,
        rssi_threshold,
        on_recv: receive,
    };
    // wisim_begin copies the configuration and wisim_schedule keeps only the
    // callback and its opaque argument.
    if unsafe { wisim_begin(&config) } != 0 {
        log(format_args!("wisim initialization failed"));
    } else if unsafe { wisim_schedule(1, initialize, ptr::null_mut()) } != 0 {
        log(format_args!(
            "could not schedule Rust protocol initialization"
        ));
    }
}

pub struct Board {
    pub id: NodeId,
    pub peers: NodeSet,
    pub random: u32,
}

impl Board {
    fn read() -> Option<Self> {
        let id = NodeId::from_letter(unsafe { wisim_self() }.to_ne_bytes()[0])?;
        let mut peers = [0; NodeId::COUNT];
        // The C helper writes at most the supplied capacity.
        let count = unsafe { wisim_rust_peers(peers.as_mut_ptr(), peers.len()) };
        let peers = peers[..count]
            .iter()
            .filter_map(|&byte| NodeId::from_letter(byte))
            .collect();
        Some(Self {
            id,
            peers,
            random: unsafe { esp_random() },
        })
    }
}

pub struct Runner<P> {
    state: UnsafeCell<Option<P>>,
    timer: Timer,
}

// All callers that access state must uphold the dispatcher contract of the
// unsafe entry points. The application does not access it outside that task.
unsafe impl<P: Send> Sync for Runner<P> {}

impl<P: Protocol + Send> Runner<P> {
    pub const fn new(timer: Timer) -> Self {
        Self {
            state: UnsafeCell::new(None),
            timer,
        }
    }

    /// Initialize this runner on the C dispatcher, after radio startup.
    ///
    /// # Safety
    /// Only call from the dispatcher task, without reentering the runner.
    pub unsafe fn initialize(&self, make_protocol: impl FnOnce(Board) -> P) {
        let state = unsafe { &mut *self.state.get() };
        if state.is_none() {
            if let Some(board) = Board::read() {
                let protocol = state.insert(make_protocol(board));
                protocol.on_timed_event(now_ms(), Event::Start, &mut |action| self.execute(action));
            }
        }
    }

    /// Dispatch a C receive callback.
    ///
    /// # Safety
    /// Only call from the dispatcher task, without reentering the runner.
    /// For a non-null pointer and a valid length, `bytes` must point to that
    /// many initialized bytes that stay valid and immutable for this call.
    pub unsafe fn receive(&self, from: c_char, bytes: *const u8, len: usize) {
        if bytes.is_null() || !(1..=MAX_PACKET_LEN).contains(&len) {
            return;
        }
        if let Some(from) = NodeId::from_letter(from.to_ne_bytes()[0]) {
            let bytes = unsafe { core::slice::from_raw_parts(bytes, len) };
            unsafe { self.dispatch(Event::Receive { from, bytes }) };
        }
    }

    /// Dispatch a one-shot timer from C.
    ///
    /// # Safety
    /// Only call from the dispatcher task, without reentering the runner.
    pub unsafe fn timer(&self, context: *mut c_void) {
        // C preserves this opaque pointer without dereferencing it.
        if let Some(id) = (context as usize)
            .checked_sub(1)
            .and_then(|id| TimerId::try_from(id).ok())
        {
            unsafe { self.dispatch(Event::Timer(id)) };
        }
    }

    unsafe fn dispatch(&self, event: Event<'_>) {
        let state = unsafe { &mut *self.state.get() };
        if let Some(protocol) = state {
            protocol.on_timed_event(now_ms(), event, &mut |action| self.execute(action));
        }
    }

    fn execute(&self, action: Action<'_>) {
        let status = match action {
            Action::Broadcast(bytes) if (1..=MAX_PACKET_LEN).contains(&bytes.len()) => unsafe {
                wisim_broadcast(bytes.as_ptr(), bytes.len())
            },
            Action::Unicast { to, bytes } if (1..=MAX_PACKET_LEN).contains(&bytes.len()) => unsafe {
                wisim_unicast(
                    c_char::from_ne_bytes([to.byte()]),
                    bytes.as_ptr(),
                    bytes.len(),
                )
            },
            Action::Broadcast(_) | Action::Unicast { .. } => -1,
            Action::SetTimer { after_ms, id } => {
                let context = ptr::without_provenance_mut(usize::from(id) + 1);
                unsafe { wisim_schedule(after_ms.max(1), self.timer, context) }
            }
            Action::Report(message) => {
                log(message);
                return;
            }
        };
        if status != 0 {
            log(format_args!(
                "wisim rejected a protocol send or timer request"
            ));
        }
    }
}

struct LogBuffer {
    bytes: [u8; 192],
    len: usize,
}

impl Write for LogBuffer {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let mut count = text.len().min(self.bytes.len() - self.len);
        while !text.is_char_boundary(count) {
            count -= 1;
        }
        self.bytes[self.len..self.len + count].copy_from_slice(&text.as_bytes()[..count]);
        self.len += count;
        if count == text.len() {
            Ok(())
        } else {
            Err(fmt::Error)
        }
    }
}

fn log(message: fmt::Arguments<'_>) {
    let mut buffer = LogBuffer {
        bytes: [0; 192],
        len: 0,
    };
    let _ = buffer.write_fmt(message);
    unsafe { wisim_rust_log(buffer.bytes.as_ptr(), buffer.len) };
}
