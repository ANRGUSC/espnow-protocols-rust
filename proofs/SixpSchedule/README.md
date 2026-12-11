# 6P-style schedule negotiation proof targets

Source of intent: [RFC 8480 §§3.3.2, 3.4.4, 3.4.6.2](https://www.rfc-editor.org/rfc/rfc8480.html) defines three-step transactions, timeouts, and inconsistency handling. The demo uses fixed peers, one cell per ADD, a scoped binary wire format, and a software slot schedule. The initiator installs when it requests confirmation, since the demonstration does not receive a confirming MAC acknowledgment.

| Rank | Statement and implementation | Premises and challenges |
| --- | --- | --- |
| 1 | For all 8-bit offered and confirmed coordinates, `transition::matching_confirm` succeeds exactly when both fields match. `Demo::step` calls it before installing an RX cell. | A same-slot wrong-channel confirmation is rejected by the production host test. Removing the channel comparison admits it. A separate local result covers the slot and channel range guard. |
| 2 | In one matching exchange, the confirmed RX coordinate equals the initiator's TX coordinate. The Rust-linked theorem derives this coordinate equality from the extracted responder guard. | Fixed authentic pair, matching session and sequence, same offer and final frame, no reset through the commit boundary. The checked proof interprets the selected guard in an abstract exchange, not the receiver wrapper, retransmits or frame matching across distinct transactions. |
| 3 | A lost final confirmation can leave TX installed while RX stays absent. | A finite exchange witness exhibits this state. Host fixtures additionally exercise timeout, paired maintenance, and rejection of stale old-generation traffic. A full Rust-linked proof of recovery and safe replay across session changes remains a target. |

Observe cell coordinates at the point of logical installation. A schedule observer need not assume anything about actual slot service. Physical clock synchronization, link retries, throughput, and probabilistic progress need separate models and experiments.
