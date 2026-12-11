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
        CoapConfirmable(coap_confirmable::Demo),
        Trickle(trickle::Demo),
        TagAggregation(tag_aggregation::Demo),
        GCounter(g_counter::Demo),
        SprayAndWait(spray_and_wait::Demo),
        PagedDissemination(paged_dissemination::Demo),
        CtpCollection(ctp_collection::Demo),
        DistributedSnapshot(distributed_snapshot::Demo),
        StabilizingRing(stabilizing_ring::Demo),
        PushSum(push_sum::Demo),
        FtspSync(ftsp_sync::Demo),
        SixpSchedule(sixp_schedule::Demo),
        OrwForwarding(orw_forwarding::Demo),
        BeaconEtx(beacon_etx::Demo),
        BcpCollection(bcp_collection::Demo),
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
                "coap-confirmable" => Self::CoapConfirmable(coap_confirmable::Demo::for_demo(id)),
                "trickle" => Self::Trickle(trickle::Demo::with_seed(id, random)),
                "tag-aggregation" => Self::TagAggregation(tag_aggregation::Demo::for_demo(id)),
                "g-counter" => Self::GCounter(g_counter::Demo::for_demo(id)),
                "spray-and-wait" => Self::SprayAndWait(spray_and_wait::Demo::for_demo(id)),
                "paged-dissemination" => {
                    Self::PagedDissemination(paged_dissemination::Demo::for_demo(id))
                }
                "ctp-collection" => Self::CtpCollection(ctp_collection::Demo::for_demo(id)),
                "distributed-snapshot" => {
                    Self::DistributedSnapshot(distributed_snapshot::Demo::for_demo(id))
                }
                "stabilizing-ring" => Self::StabilizingRing(stabilizing_ring::Demo::for_demo(id)),
                "push-sum" => Self::PushSum(push_sum::Demo::for_demo(id)),
                "ftsp-sync" => Self::FtspSync(ftsp_sync::Demo::for_demo(id)),
                "sixp-schedule" => Self::SixpSchedule(sixp_schedule::Demo::for_demo(id)),
                "orw-forwarding" => Self::OrwForwarding(orw_forwarding::Demo::for_demo(id)),
                "beacon-etx" => Self::BeaconEtx(beacon_etx::Demo::for_demo(id)),
                "bcp-collection" => Self::BcpCollection(bcp_collection::Demo::for_demo(id)),
                _ => panic!("unknown protocol"),
            }
        }
    }

    impl Protocol for Demo {
        fn on_event(&mut self, event: Event<'_>, emit: &mut dyn FnMut(Action<'_>)) {
            self.on_timed_event(0, event, emit);
        }

        fn on_timed_event(
            &mut self,
            now_ms: u64,
            event: Event<'_>,
            emit: &mut dyn FnMut(Action<'_>),
        ) {
            match self {
                Self::Hello(node) => node.on_timed_event(now_ms, event, emit),
                Self::Flooding(node) => node.on_timed_event(now_ms, event, emit),
                Self::Echo(node) => node.on_timed_event(now_ms, event, emit),
                Self::Aodv(node) => node.on_timed_event(now_ms, event, emit),
                Self::Consensus(node) => node.on_timed_event(now_ms, event, emit),
                Self::Election(node) => node.on_timed_event(now_ms, event, emit),
                Self::Commit(node) => node.on_timed_event(now_ms, event, emit),
                Self::CoapConfirmable(node) => node.on_timed_event(now_ms, event, emit),
                Self::Trickle(node) => node.on_timed_event(now_ms, event, emit),
                Self::TagAggregation(node) => node.on_timed_event(now_ms, event, emit),
                Self::GCounter(node) => node.on_timed_event(now_ms, event, emit),
                Self::SprayAndWait(node) => node.on_timed_event(now_ms, event, emit),
                Self::PagedDissemination(node) => node.on_timed_event(now_ms, event, emit),
                Self::CtpCollection(node) => node.on_timed_event(now_ms, event, emit),
                Self::DistributedSnapshot(node) => node.on_timed_event(now_ms, event, emit),
                Self::StabilizingRing(node) => node.on_timed_event(now_ms, event, emit),
                Self::PushSum(node) => node.on_timed_event(now_ms, event, emit),
                Self::FtspSync(node) => node.on_timed_event(now_ms, event, emit),
                Self::SixpSchedule(node) => node.on_timed_event(now_ms, event, emit),
                Self::OrwForwarding(node) => node.on_timed_event(now_ms, event, emit),
                Self::BeaconEtx(node) => node.on_timed_event(now_ms, event, emit),
                Self::BcpCollection(node) => node.on_timed_event(now_ms, event, emit),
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
