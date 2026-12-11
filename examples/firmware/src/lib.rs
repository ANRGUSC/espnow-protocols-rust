#![cfg_attr(target_os = "none", no_std)]

#[cfg(target_os = "none")]
mod firmware {
    use core::ffi::{c_char, c_void};
    use espnow::{Board, Runner};
    use protocol_api::{Action, Event, NodeId, Protocol};

    // A single statically allocated node holds any demo without an allocator.
    #[allow(clippy::large_enum_variant)]
    enum Demo {
        Hello(hello::Hello),
        Flooding(flooding::Flood),
        Echo(echo::Echo),
        Aodv(aodv::Aodv),
        Consensus(consensus::Consensus),
        Election(leader_election::Election),
        Commit(two_phase_commit::TwoPhaseCommit),
    }

    impl Demo {
        fn from_board(board: Board) -> Self {
            let Board { id, peers, random } = board;
            match option_env!("ESPNOW_PROTOCOL").unwrap_or("flooding") {
                "hello" => Self::Hello(hello::Hello(id)),
                "flooding" => Self::Flooding(flooding::Flood::new(id)),
                "echo" => Self::Echo(echo::Echo::new(id, peers)),
                "aodv" => Self::Aodv(aodv::Aodv::new(id, NodeId::letter(b'E'))),
                "consensus" => Self::Consensus(consensus::Consensus::new(id, random & 1 == 1)),
                "leader-election" => Self::Election(leader_election::Election::new(id, random)),
                "two-phase-commit" => Self::Commit(two_phase_commit::TwoPhaseCommit::new(
                    id,
                    id != NodeId::letter(b'R'),
                )),
                _ => panic!("unknown protocol"),
            }
        }
    }

    impl Protocol for Demo {
        fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
            match self {
                Self::Hello(node) => node.on_event(event, emit),
                Self::Flooding(node) => node.on_event(event, emit),
                Self::Echo(node) => node.on_event(event, emit),
                Self::Aodv(node) => node.on_event(event, emit),
                Self::Consensus(node) => node.on_event(event, emit),
                Self::Election(node) => node.on_event(event, emit),
                Self::Commit(node) => node.on_event(event, emit),
            }
        }
    }

    static RUNNER: Runner<Demo> = Runner::new(on_timer);

    extern "C" fn on_timer(context: *mut c_void) {
        // wisim invokes this only on its dispatcher task.
        unsafe { RUNNER.timer(context) };
    }

    extern "C" fn on_receive(from: c_char, bytes: *const u8, len: usize) {
        // wisim supplies its dispatch buffer for the duration of this call.
        unsafe { RUNNER.receive(from, bytes, len) };
    }

    extern "C" fn initialize(_: *mut c_void) {
        // Initialization runs as the first timer on the dispatcher task.
        unsafe { RUNNER.initialize(Demo::from_board) };
    }

    #[no_mangle]
    pub extern "C" fn rust_firmware_start(channel: u8, rssi_threshold: i8) {
        // ESP-IDF calls app_main once per boot.
        unsafe { espnow::start(channel, rssi_threshold, on_receive, initialize) };
    }

    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
        extern "C" {
            fn abort() -> !;
        }
        unsafe { abort() }
    }
}
