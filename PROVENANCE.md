# Provenance

Per-milestone origin, development verification and AI-assistance statements. Absolute local paths are
replaced by placeholders (`<WORKSPACE>`, `<ARCHIVE_HOME>`, `<EVIDENCE>`, `~`).

## `nonattainment/20261225T161046Z-v1`

Research handoff (ZIP, sha256 recorded) with the theorem contract for p = 13; formalization in a local Lean 4.37.1 / Mathlib v4.37.1 workspace: exact root and upper bound, exact stress, near field, finite improvement, reduction of the lower bound to a far-field statement, and a far-field certificate library (P13Cert) generated from an exactly replayed branch-and-bound search with moving-witness relaxation leaves (checker and tooling ported from the p = 16 project). Strict checks (verify, axiom audit, raw #print axioms) recorded in the local research journal.

- First verified (UTC): 2026-12-25T16:10:46Z — evidence: researchctl
- Verification completed (UTC): 2026-12-26T13:39:39Z
- Clock: local system clock, UTC, 1 s resolution; NTPSynchronized=no at capture time
- Handoff fingerprint (SHA-256; the handoff itself is retained privately): `a14eb37117e51549119ef935affc142ce201f5266fb70933871827df7f0cd70c`
- `P13.p13_claims`: researchctl `CHECK_FINISHED` at 2026-12-25T16:10:46Z (Research/ExactOptimalityP13/.autonomy/events.jsonl line 37, step S0002)
- Workspace sources: `Research/ExactOptimalityP13/cert/P13Cert/Final.lean` → `Research/ExactOptimalityP13/cert/P13Cert/Final.lean`, `Research/ExactOptimalityP13/REPORT.md` → `proof/REPORT.md`, `Research/ExactOptimalityP13/ROADMAP.md` → `proof/ROADMAP.md`
- AI assistance: Lean formalization, certificate generation and verification scripts were developed with Claude Code assistance under the authors' direction; the mathematical results are attributed to the authors.

## `optimality/20261225T161325Z-v1`

Research handoff (ZIP, sha256 recorded) with the theorem contract for p = 13; formalization in a local Lean 4.37.1 / Mathlib v4.37.1 workspace: exact root and upper bound, exact stress, near field, finite improvement, reduction of the lower bound to a far-field statement, and a far-field certificate library (P13Cert) generated from an exactly replayed branch-and-bound search with moving-witness relaxation leaves (checker and tooling ported from the p = 16 project). Strict checks (verify, axiom audit, raw #print axioms) recorded in the local research journal.

- First verified (UTC): 2026-12-25T16:13:25Z — evidence: researchctl
- Verification completed (UTC): 2026-12-26T13:39:39Z
- Clock: local system clock, UTC, 1 s resolution; NTPSynchronized=no at capture time
- Handoff fingerprint (SHA-256; the handoff itself is retained privately): `a14eb37117e51549119ef935affc142ce201f5266fb70933871827df7f0cd70c`
- `P13.lowerBound`: researchctl `CHECK_FINISHED` at 2026-12-25T16:13:25Z (Research/ExactOptimalityP13/.autonomy/events.jsonl line 51, step S0002)
- `P13.p13_main`: researchctl `CHECK_FINISHED` at 2026-12-25T16:12:08Z (Research/ExactOptimalityP13/.autonomy/events.jsonl line 44, step S0002)
- Workspace sources: `Research/ExactOptimalityP13/cert/P13Cert/Final.lean` → `Research/ExactOptimalityP13/cert/P13Cert/Final.lean`, `Research/ExactOptimalityP13/REPORT.md` → `proof/REPORT.md`, `Research/ExactOptimalityP13/ROADMAP.md` → `proof/ROADMAP.md`
- AI assistance: Lean formalization, certificate generation and verification scripts were developed with Claude Code assistance under the authors' direction; the mathematical results are attributed to the authors.

# Publication provenance

## Replication

On December 31, 2026 the researcher, Pawel Kalczynski, reported that the replicability of the exact proof for
p = 13 is confirmed. This entry records that report. The logs of that run are not included here.
The milestone records above remain the evidence of the original verification.
Replication is not an independent human review of the mathematics.

## Publication changes

Baseline commit before the publication changes: `28756019d0529c5a4a17dc67c17dd0c259c66649`

On December 31, 2026, `README.md` was rewritten in the format of the p <= 10 repositories, `REFERENCES.md` was
added, and `CITATION.cff`, `THIRD_PARTY.md`, `RELEASE_CHECKLIST.md` and this section were updated.
The programs and data that generated the certificates were added on the same day; `Research/ExactOptimalityP13/REGENERATION.md`
describes them, the changes made to two of them, and the tests.

The `SHA256SUMS` entries were refreshed. The Lean sources, certificates, dependency pins, verification scripts,
research report and milestone records are unchanged from the baseline commit.

After the release, the DOI was added to `README.md`, `CITATION.cff`, `RELEASE_CHECKLIST.md` and this file, and
their `SHA256SUMS` entries were refreshed. Release `v1.0.0`: commit `feee262947c43fac7459c11cc15d3e487630bc9b`, DOI 10.5281/zenodo.25836257.

Git timestamps alone are not proof of public priority.
