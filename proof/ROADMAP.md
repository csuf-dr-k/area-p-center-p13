# p = 13 exact optimality: roadmap

## Status 2026-12-25: PROVED, AXIOM-AUDITED, pending the researcher's review

`P13.p13_claims` (`cert/P13Cert/Final.lean`, sha256 `15888b0d…c888`) proves the whole frozen register without hypotheses: (C0),
the bracket, (U), (L), `rho 13 Q = R13`, `IsLeast`, (N1), (N2). Axioms: `propext`, `Classical.choice`, `Quot.sound` only.
Details: `REPORT.md`. Journal: `PROGRESS.md`.

## Remaining (not mathematical)
1. The researcher's review (REPORT, section 11).
2. The private archive is `csuf-dr-k/area-p-center-p13` (REPORT, section 12). A public release needs a separate decision.
3. A clean-room rebuild (about 250 core-hours).
4. The `researchctl` checkpoint of step S0002: the library exceeds the 2 GiB snapshot limit.

## Not attempted
Uniqueness of the optimal layout.

## Lessons for the next p
- Near the optimum, cut along the faces of the acceptance boxes, and keep the search's floating-point margin well below the
  smallest exact slack (engine 4: `accpeel=0.05 marg=5e-7`). The exact replay and the Lean kernel check every leaf anyway.
- A search subtree that never closes is a reason to look at one box by hand before splitting it further.
- A trial skeleton without the older image cuts gave no smaller certificate: at least 2.7·10⁶ leaves in an unfinished sample
  (floating point, NOT MECHANICALLY VERIFIED).
