# Lean verification roadmap

Start with the versioned flood's receive path. The properties below are proof targets for the Rust port.

- **Single-node correctness** covers the full behavior of an extracted handler for every input and every well-formed initial state. A local history theorem can also describe what that node retains after any sequence of events.
- **Global theorems** describe a network of nodes running those handlers. Agreement, conditional delivery, and a bound on aggregate broadcast requests each need their own trace statement and assumptions.

## Run the flooding verification

On Linux, install Elan and Rustup and put the `aeneas` and `charon` executables from the pinned [Aeneas release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.10-0a8562f) on `PATH`. From the repository root, run:

```sh
bash scripts/verify-protocol flooding
```

The script regenerates `Flooding/Generated/` from the production `protocols/flooding/src/wire.rs` using the ESP32-C3 Rust target, then builds the flooding proof library and checks the axioms used by its public results. `Flooding/Spec.lean` defines the independent byte-level specification. `Flooding/Local.lean` connects the extracted handler to that specification. `Flooding/Trace.lean` transfers the network theorems to traces that run the extracted handler. These traces count broadcast requests and take delivered frames as inputs. The runtime's packet delivery, state storage, and behavior across a reboot are separate obligations.

The `Lean verification` workflow selects proof jobs from the Git change. Changes to a registered protocol's crate or proof directory select its job. Shared dependency changes select all registered jobs. A change outside the registered proof inputs skips extraction. The aggregate check reports whether the selected jobs passed or whether there were no affected proof targets.

See the [Echo proof targets, assumptions, and run commands](Echo/README.md) for the Echo-specific milestone.

The [two-phase commit milestone](TwoPhaseCommit/README.md) covers one transaction with C as coordinator and P, Q, and R as participants.

The [Hello milestone](Hello/README.md) covers packet framing, one-shot timer schedules, and authentic report provenance.

The [leader election milestone](LeaderElection/README.md) covers the ranking rule, forwarding once per origin, and agreement under explicit delivery assumptions.

The [flood-and-majority milestone](Consensus/README.md) covers vote accounting, the strict majority decision, and agreement when vote sets match at decision time.

The [AODV milestone](Aodv/README.md) covers local routing rules and loop freedom for authentic advertisement histories.

For each protocol verification milestone, record wall-clock time for target selection, Rust preparation and extraction, local Lean correspondence, global proofs, simulator regressions, and CI validation. Distinguish overlapping work, runner time, and environment disruptions. Use the same phases when comparing examples.

## Network model and extraction

Use a finite set of configured nodes with one state per node. Each step delivers a local request, a timer, or a packet to one node, runs that node's Rust transition, and records its actions. A broadcast request counts once even if the runtime delivers it to many neighbors. Packets may be lost, duplicated, delayed, or reordered. A delivery carries the original sending node and bytes, and refers to an earlier send over an allowed link. Model arbitrary raw bytes at the decoder separately. Add restart, forged senders, and link changes as explicit extensions when a theorem needs them.

Extract the pure Rust state transitions with Aeneas configured for `riscv32imc-unknown-none-elf`. Keep node IDs, versions, counters, hop limits, packet bounds, and overflow behavior at their Rust widths. Prove the local lemmas over the extracted functions and lift them to the network with induction on finite traces. If extraction covers only the deciding function, state and discharge a separate correspondence obligation for the event handler: one accepted result becomes exactly the specified action, and every such action comes from an accepted result. Formatting, action callbacks, the simulator, and the C adapter sit outside that initial extraction boundary.

Pin the extraction and Lean toolchains. In CI, regenerate the translation, build the Lean target, and inspect `#print axioms` for each public theorem. Use the host tests and a behavior-changing Rust mutation to check that the proof and tests exercise the same code path. Track delivery and termination separately from safety. A model that permits arbitrary loss also permits no delivery at all.

## Versioned flooding: single-node correctness

Define a production Rust receive entry point such as `handle_frame(state, bytes)` that returns the next state and its optional rebroadcast request. Route reception through that entry point in both the simulator and ESP adapter, and extract the whole entry point with Aeneas. Keep diagnostic reporting outside the protocol-action result.

**Byte-to-action theorem.** For every well-formed Rust node state, including an empty state, and every finite byte string representable as a Rust slice, the handler terminates without panicking or accessing bytes out of bounds. Its output follows the three cases below.

| Input | Required state and action |
| --- | --- |
| Rejected by the frame or stream policy | State is unchanged and no protocol action is emitted. |
| Valid update with a strictly newer version, or the first valid update into an empty state | Install exactly the received version and payload. Emit one rebroadcast request carrying that update. |
| Any other valid update | State is unchanged and no protocol action is emitted. |

The reference example rejects the wrong publisher and version zero and uses a six-byte snapshot format. The current Rust port accepts any valid `A`–`Z` origin and accepts version zero into an empty state. Its frame is a six-byte header (`0x02`, one origin byte, four little-endian version bytes) followed by zero to 32 payload bytes. Specify the policy before proving it. If the project adopts the example's stricter policy, change the production handler and test rejection of wrong publishers and version zero. On a relayed frame, check the original publisher field separately from the immediate sender.

**Wire-format theorem.** For every valid snapshot, decoding its encoding returns the original snapshot. Prove separately that the encoder emits the specified bytes and length, including the tag, origin, byte order, and exact payload bytes for the current format. Use a non-symmetric version such as `0x01020304` as a test vector. Round-trip testing alone can miss a shared byte-order error.

**Maximum-version history theorem.** After any finite sequence of receive and local publication events, the stored version is the maximum of the initial version and all valid versions processed by that node, or empty if none exist. The stored value is the payload of the first valid occurrence of that maximum, counting an initial snapshot as preceding all inputs. This shows what the node retains despite duplicates, stale arrivals, and conflicting values at the same version. Verify the publication path against the same strict-advance rule.

These results give “bug-free locally” a precise scope. The extracted production handler satisfies its specification for every input under the Rust state invariant. ESP-IDF callbacks, queue overflow, radio transmission, and reboot recovery need separate contracts. The frame and stream policy still needs review against the intended protocol.

## Versioned flooding: global theorems

- **Agreement.** If every valid publication and initial snapshot assigns a unique payload to each version in the stream, two nodes storing the same version store the same payload. Under loss or reordering, nodes can hold different versions. They converge to the same state once all of them have installed the same highest version.
- **Conditional delivery.** Let \(v\) be the highest version in the initial snapshots and valid publications. A node installs \(v\) if the trace carries it along a path of eligible forwards from a source that emitted it. An intermediate node that already installed \(v\) can use its earlier broadcast to satisfy the path condition. Once a node has \(v\), it retains that version for the rest of the trace. Connectivity alone cannot guarantee delivery for a one-shot flood under arbitrary loss.
- **Broadcast bound.** For every finite network of \(N\) nodes, every version \(v\) in the stream, and every finite sequence of publications and receptions with retained node state, at most \(N\) broadcast requests carry \(v\), including the original publication. Prove that each node can request a broadcast of \(v\) only on its first strict advance to \(v\), then sum across nodes. If the implementation gains independent version streams, count requests per stream and version. The bound counts protocol requests even when packets are dropped. Driver retries and radio transmissions require separate accounting.

Check the empty network, repeated publication, stale arrival after a newer update, the largest encoded version, conflicting same-version payloads, and total loss. A three-node line with complete delivery can attain the bound. Change `<` to `<=` as a negative control. The duplicate-publication test and the freshly extracted proof should both fail. The earlier (N\)-bound proof is a reference result to reproduce against this port. A reboot requires a recovered watermark or a separately modeled epoch.

## Protocol properties

| Protocol | Single-node targets | Global targets and assumptions |
| --- | --- | --- |
| Hello | Only the configured initiator broadcasts. A scheduled send uses the expected encoding and requests one successor timer. Receipt reports a decoded packet without relaying it. Test malformed input and a timer delivered to a non-initiator. | Bound the number of broadcasts over an interval under one-shot timers and a single start. A receiver reports a greeting only if the trace delivers it. |
| Echo / spanning tree | Choose one parent per run. Complete after one response from each expected neighbor. Distinguish a child's completed subtree from a rejected cross-edge. A duplicate EXPLORE from the parent cannot complete a pending subtree. | Parent edges point to nodes that started exploring earlier and form an acyclic tree rooted at the initiator. Each reported child chose the reporter as parent. Full coverage and completion require suitable connectivity and delivery. Check crossed explores on a triangle, duplicate ECHOs, a leaf, and an isolated root. Scope the trace to one run while packets lack run IDs. |
| AODV / route discovery | Record the reverse route for an accepted request. Forward replies via a reverse route, increasing hop count without wrapping. Replace a route only with a fresher sequence number or a shorter route at the same sequence number. Suppress duplicates while the full request identity is cached. | For loop freedom, prove that every next hop improves a common rank, typically a greater destination sequence number or, at equal sequence number, a smaller hop count. Check cached replies against route sequence and distance, stale replies, and the effects of overflow and expiry on rank. |
| Flood-and-majority | Count at most one valid binary vote per origin. Decide the majority of votes collected at the decision event with the implemented tie rule. A later timer cannot change a stored decision. Check duplicates, invalid values, ties, and late votes. | Agreement requires a common vote set by the decision events or a stronger decision rule. Two isolated nodes with opposite votes can each see only their own vote and decide differently. |
| Leader election | Track the maximum eligible announcement, including the node's own, under `(priority, node ID)`. Duplicate announcements leave it unchanged. | Nodes that see the same eligible announcements agree. A common leader at report time requires dissemination of the maximum candidate. With first-seen ties, two equally ranked nodes can each keep themselves as leader. |
| Two-phase commit | Count at most one vote per configured participant. The coordinator commits only after receiving YES from all participants. A prepared participant accepts a decision only from the coordinator. Neither role switches decisions. Check foreign and duplicate votes, non-coordinator decisions, and missing votes. | With authentic sender identities and one transaction, participants that decide agree with the coordinator. Loss can block completion. Restart safety needs durable prepared and decision state and a transaction ID that survives restarts. |

## API, codecs, and runtimes

- Prove decode-after-encode for each supported packet and that every accepted byte string has valid fields. Test truncation, unknown tags, invalid IDs, endian boundaries, maximum lengths, and the chosen policy for trailing bytes. Prove encoded lengths fit the adapter's send limit.
- Prove per-transition framing: only the destination node's state changes, a timer is addressed to its originating node, and actions carry valid node IDs. Model one-shot timer delivery and catch accidental synchronous re-entry in runtime tests.
- Use a reference trace model to compare the simulator's delivery and action accounting. Each accepted delivery must originate in an earlier send, preserve bytes and sender, and respect the configured topology. A broadcast log entry must count the request once regardless of the number of deliveries.
- Treat the ESP-NOW boundary as an integration obligation. Check callback serialization, FFI layout, buffer lifetime, timer units, peer mapping, and error handling. Run the same packet and timer traces on the host simulator and against a C stub, then exercise real ESP32-C3 boards. Report requested actions, transmission attempts, and delivered packets as separate quantities.

## Order of work

1. Extract and prove the flood's production byte-to-action handler and wire-format theorem.
2. Prove the single-node maximum-version history theorem across reception and publication.
3. Lift the local results to network agreement and conditional delivery. Reproduce the \(N\)-broadcast bound and run the duplicate-forward negative control.
4. Reuse the trace model for Echo and two-phase commit. Prove the leader and vote aggregation invariants and capture the loss and tie counterexamples. Verify Hello alongside the shared codec checks.
5. Prove AODV's local route and cache invariants, then determine whether the implementation maintains the next-hop ranking invariant needed for a global loop-freedom theorem.
