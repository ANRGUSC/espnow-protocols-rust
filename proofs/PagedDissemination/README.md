# Deluge-style object transfer

Targets identified at Rust revision `ac0feab25b4b6bf232bdf0119e54480dbb28c659`. Hui and Culler's page hierarchy, selective repair, and redundant integrity checks motivate the bounded prototype. The demo binds one publisher to a 16-byte maximum in-memory object. Widely deployed Deluge adds epidemic relaying and additional traffic control. [Deluge, §3](https://doi.org/10.1145/1031495.1031506)

1. **Staged completion has every validated page.** For any staged manifest with one to four pages, a position-indexed certificate has exactly one entry per required page, every entry names the staged version, every required chunk is present, and each observed page CRC equals its expected CRC. The staged report and page validations are logical protocol actions. `Demo::receive` checks `transition::page_ready`; `Demo::staged` checks `all_pages_ready`. `rust_staged_certificate_covers_manifest` checks these extracted checks on a projected certificate. The projection assumes the wrapper binds each receipt to its page slot and the retained authentic manifest. Loss, duplicates and reordering require no fairness for this safety statement. The selective-repair fixture stages two pages. Omitting the last chunk or flipping the CRC comparison distinguishes the contract. Formalized, with CI evidence recorded by protocol job.
2. **Exact local eligibility.** For every `U8` mask and count and every CRC pair, extracted `page_ready` succeeds exactly in the four allowed full-mask classes with equal CRC. `rust_page_ready_correct` refines the `pageReady` model. The decoder, CRC polynomial calculation, sender admission and positional wrapper are distinct obligations. The mixed-version and corrupt-page fixture exercises the observed rejection and repair. An inequality-for-equality mutation is the negative control. Formalized.
3. **Conditional repair progress.** After the source stabilizes at a version, a receiver eventually stages it if each requested missing chunk of each incomplete page is delivered correctly, reception and request service continue, and the object fits the bound. A permanent last-chunk loss wedges the selected page. Prove by a well-founded measure over remaining chunks after the last corrupt attempt. Proposed. A stronger CRC claim about cryptographic identity needs authentication and an explicit collision assumption.

Trace replay supplies tested cross-language correspondence. Board storage, boot activation, power loss, timing and radio service are outside these theorem boundaries.

```sh
cargo test --locked -p paged-dissemination
bash scripts/verify-protocol paged-dissemination
```
