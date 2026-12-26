# Area p-center problem for p = 13

> **Private development archive.** Dated, machine-checked research milestones kept in a private
> repository. Development verification is **not** an independent clean-room reproduction and **not**
> peer review. This is not a public release.

Exact results for covering the closed unit square by thirteen closed Euclidean disks of equal minimum radius: the exact optimal radius R13 of an asymmetric layout, its global optimality, and finite non-attainment, formally verified in Lean 4 with Mathlib.

## Results

| Claim | Status | Lean declaration(s) | First verified (UTC) | Milestone tag |
|---|---|---|---|---|
| `nonattainment` — Finite non-attainment for p = 13 | VERIFIED_STANDARD_FOUNDATIONS | `P13.p13_claims` | 2026-12-25T16:10:46Z | `proof/nonattainment/20261225T161046Z-v1` |
| `optimality` — Exact global minimum covering radius for p = 13 | VERIFIED_STANDARD_FOUNDATIONS | `P13.lowerBound`, `P13.p13_main` | 2026-12-25T16:13:25Z | `proof/optimality/20261225T161325Z-v1` |

## Exact statements

### Finite non-attainment for p = 13 (`nonattainment`, revision 1)

**Statement.** Q = [0,1]^2 (closed); Pt = R x R; sqd = squared Euclidean distance; Cover S F r := 0 <= r and every v in S has some i with sqd v (F i) <= r^2 (closed disks, repeated centers allowed); rho p S := sInf {r | exists F : Fin p -> Pt, (forall i, F i in Q) and Cover S F r}; R13 := sqrt of the t-coordinate (index 26) of the unique root, in an explicit rational box Bx (half-width 10^-35), of the exact 106-variable degree-2 algebraic system of the handoff encoding an asymmetric thirteen-disk layout (19431237143171902878/10^20 < R13 < 19431237143171902879/10^20). Theorem (non-attainment, with the full claim register): for every finite set V of points of Q (including the empty set), rho 13 V < R13 and rho 13 V < rho 13 Q; together with the existence and uniqueness of the root in Bx and the bracket of R13, the covering of Q at R13 with centers in Q, the lower bound (L), rho 13 Q = R13 and IsLeast {r | exists F, Cover Q F r} R13.

**Scope.** Proved: (N1) rho 13 V < R13 and (N2) rho 13 V < rho 13 Q for every finite V contained in Q, as part of P13.p13_claims, which also states (C0), the bracket, (U), (L), rho 13 Q = R13 and IsLeast. Not claimed: anything about infinite proper subsets of Q.

**Formal declarations.**

- `P13.p13_claims` in `Research/ExactOptimalityP13/cert/P13Cert/Final.lean`; axioms: propext, Classical.choice, Quot.sound

Elaborated types: `verification/milestones/nonattainment/20261225T161046Z-v1/statements.log`.

**Known limitations.**

- The far field rests on 4916 generated certificate modules plus Base, Check and Final (4919 files, 10557074329 bytes of Lean source, 3325467 relaxation leaves); each module was kernel-checked once when Lake built it; no independent replay of the build output (e.g. lean4checker) and no clean-room rebuild has been done.
- The far-field engine and the generators are untrusted floating-point/heuristic tooling; every certificate is re-checked by the Lean kernel.
- The candidate layout is the one supplied in the research handoff; citation metadata pending.
- Not yet reviewed by the researchers (AXIOM-AUDITED, not RESEARCH-REVIEWED).

### Exact global minimum covering radius for p = 13 (`optimality`, revision 1)

**Statement.** Q = [0,1]^2 (closed); Pt = R x R; sqd = squared Euclidean distance; Cover S F r := 0 <= r and every v in S has some i with sqd v (F i) <= r^2 (closed disks, repeated centers allowed); rho p S := sInf {r | exists F : Fin p -> Pt, (forall i, F i in Q) and Cover S F r}; R13 := sqrt of the t-coordinate (index 26) of the unique root, in an explicit rational box Bx (half-width 10^-35), of the exact 106-variable degree-2 algebraic system of the handoff encoding an asymmetric thirteen-disk layout (19431237143171902878/10^20 < R13 < 19431237143171902879/10^20). Theorem (optimality): (L) for every F : Fin 13 -> Pt (centers anywhere in the plane) and every real r, Cover Q F r implies R13 <= r; the candidate layout covers Q at R13 with centers in Q; hence rho 13 Q = R13, and R13 is the least r such that some F covers Q at radius r (IsLeast {r | exists F, Cover Q F r} R13).

**Scope.** Proved: the lower bound (L) with unrestricted centers, the existence of an optimal layout with centers in Q, rho 13 Q = R13 and IsLeast. Conventions: closed unit square, closed Euclidean disks, centers unrestricted in (L), restricted to Q in rho. Not claimed: uniqueness of the optimal layout or minimality of a critical set.

**Formal declarations.**

- `P13.lowerBound` in `Research/ExactOptimalityP13/cert/P13Cert/Final.lean`; axioms: propext, Classical.choice, Quot.sound
- `P13.p13_main` in `Research/ExactOptimalityP13/cert/P13Cert/Final.lean`; axioms: propext, Classical.choice, Quot.sound

Elaborated types: `verification/milestones/optimality/20261225T161325Z-v1/statements.log`.

**Known limitations.**

- The far field rests on 4916 generated certificate modules plus Base, Check and Final (4919 files, 10557074329 bytes of Lean source, 3325467 relaxation leaves); each module was kernel-checked once when Lake built it; no independent replay of the build output (e.g. lean4checker) and no clean-room rebuild has been done.
- The far-field engine and the generators are untrusted floating-point/heuristic tooling; every certificate is re-checked by the Lean kernel.
- The candidate layout is the one supplied in the research handoff; citation metadata pending.
- Not yet reviewed by the researchers (AXIOM-AUDITED, not RESEARCH-REVIEWED).

## What is not claimed

- Only the claims listed above are asserted, each exactly as stated and within its scope. A claim does
  not imply any other property (for example, exact optimality does not by itself imply attainment,
  non-attainment, minimality or uniqueness) unless that property is listed as a separate claim.
- Conditional, literature-dependent or hybrid claims are not unconditional fully formal results.
- Development verification was run by the authors' tooling; the independent clean-room test is pending
  unless `RELEASE_CHECKLIST.md` records it.

## Reproduce

Requirements: Linux (tested on Ubuntu), Git, Bash, GNU coreutils (`sha256sum`), Python 3 (standard
library only) and [Elan](https://github.com/leanprover/elan). Lean is pinned by `lean-toolchain` (`leanprover/lean4:v4.37.1`);
Mathlib and every other package are pinned by `lake-manifest.json`.

```bash
bash verify.sh
```

`verify.sh` (1) checks `SHA256SUMS`; (2) fetches the pinned dependencies and the official Mathlib build
cache with `lake exe cache get` — a trust boundary: prebuilt Mathlib `.olean` files from the Mathlib cache
(build Mathlib from source instead to avoid it; this is much slower); (3) compares the checked-out revision
of every package with `lake-manifest.json`; (4) builds any required certificate libraries; (5) elaborates
each principal theorem from a temporary copy (sources are never modified) and audits its transitive
axioms against an exact per-theorem allowlist; (6) re-checks `SHA256SUMS`. Expected last line:
`PASS: all archived claims verified`. Results are written to `verification-run/<UTC>/`.

To reproduce one milestone exactly: `git checkout <milestone tag>` then `bash verify.sh`; its frozen input
manifest is `verification/milestones/<claim>/<UTC>-v<N>/source.sha256` (`sha256sum -c` from the repository root).

Observed development resources (per principal source file):

- `nonattainment` / `Research/ExactOptimalityP13/cert/P13Cert/Final.lean`: wall 24.94 s, peak process RSS 3.78 GiB (development machine; checking only, certificate generation was not re-run)
- `optimality` / `Research/ExactOptimalityP13/cert/P13Cert/Final.lean`: wall 24.94 s, peak process RSS 3.78 GiB (development machine; checking only, certificate generation was not re-run)

## Evidence layout

- `verification/milestones/<claim>/<UTC>-v<N>/`: `claim.json`, `statement.md`, `statements.log`, `axioms.log`,
  `compile.log`, `environment.txt`, `audit-report.json`, `source.sha256` (frozen at the proof commit).
- `verification/receipts/<claim>/<UTC>-v<N>.json`: server-generated private issue receipt (later commit).
- `RESULTS.md` and `verification/ledger.jsonl`: append-only chronology.
- Logs are sanitized copies (absolute local paths replaced by placeholders); originals are retained privately.

## License

- Original proof code, verification scripts and other software (`*.lean`, `*.py`, `*.sh`, generated
  original certificate code): **Apache-2.0** — see `LICENSE`.
- Original mathematical exposition and documentation (`proof/`, Markdown files, author-owned PDFs
  and figures): **CC-BY-4.0** — see `LICENSE-DOCS`.
- Verification logs, hashes, ledgers and receipts are factual records included for verification;
  no separate license is asserted for them.
- Dependencies (Lean, Mathlib and the packages pinned in `lake-manifest.json`) keep their own terms; see
  `THIRD_PARTY.md`. GitHub's license detection may show only the code license.
- See `NOTICE` for scope and exclusions. A license is a grant of rights, not a confidentiality control.

## Citation

See `CITATION.cff`.

## Provenance and AI assistance

See `PROVENANCE.md`.
