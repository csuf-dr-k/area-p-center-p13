# Exact global minimum covering radius for p = 13

Milestone `optimality/20261225T161325Z-v1` (tag `proof/optimality/20261225T161325Z-v1`), problem `area-p-center-p13`.

## Statement

Q = [0,1]^2 (closed); Pt = R x R; sqd = squared Euclidean distance; Cover S F r := 0 <= r and every v in S has some i with sqd v (F i) <= r^2 (closed disks, repeated centers allowed); rho p S := sInf {r | exists F : Fin p -> Pt, (forall i, F i in Q) and Cover S F r}; R13 := sqrt of the t-coordinate (index 26) of the unique root, in an explicit rational box Bx (half-width 10^-35), of the exact 106-variable degree-2 algebraic system of the handoff encoding an asymmetric thirteen-disk layout (19431237143171902878/10^20 < R13 < 19431237143171902879/10^20). Theorem (optimality): (L) for every F : Fin 13 -> Pt (centers anywhere in the plane) and every real r, Cover Q F r implies R13 <= r; the candidate layout covers Q at R13 with centers in Q; hence rho 13 Q = R13, and R13 is the least r such that some F covers Q at radius r (IsLeast {r | exists F, Cover Q F r} R13).

## Scope

Proved: the lower bound (L) with unrestricted centers, the existence of an optimal layout with centers in Q, rho 13 Q = R13 and IsLeast. Conventions: closed unit square, closed Euclidean disks, centers unrestricted in (L), restricted to Q in rho. Not claimed: uniqueness of the optimal layout or minimality of a critical set.

## Formal declarations

| Declaration | File | Observed axioms |
|---|---|---|
| `P13.lowerBound` | `Research/ExactOptimalityP13/cert/P13Cert/Final.lean` | propext, Classical.choice, Quot.sound |
| `P13.p13_main` | `Research/ExactOptimalityP13/cert/P13Cert/Final.lean` | propext, Classical.choice, Quot.sound |

Elaborated types (`#check`):

```
P13.lowerBound : P13.LowerBound
P13.p13_main : P13.rho 13 P13.Q = P13.R13 ∧
  IsLeast {r | ∃ F, P13.Cover P13.Q F r} P13.R13 ∧
    ∀ (V : Finset P13.Pt), (∀ v ∈ V, v ∈ P13.Q) → P13.rho 13 ↑V < P13.rho 13 P13.Q
```

## Fidelity assessment

Lean statements (#check): P13.lowerBound : P13.LowerBound, where LowerBound := forall (F : Fin 13 -> Pt) (r : R), Cover Q F r -> R13 <= r; P13.p13_main : rho 13 Q = R13 and IsLeast {r | exists F, Cover Q F r} R13 and forall V : Finset Pt, (forall v in V, v in Q) -> rho 13 V < rho 13 Q. These match the frozen claim: same quantifiers (all F, all real r), same domains (centers unrestricted in (L), in Q for rho), non-strict inequalities, closed disks and closed square; no hypotheses (REPORT section 9).

## Proof status

VERIFIED_STANDARD_FOUNDATIONS; reproducibility at snapshot: DEVELOPMENT_VERIFIED (not a clean-room test).

## Known limitations

- The far field rests on 4916 generated certificate modules plus Base, Check and Final (4919 files, 10557074329 bytes of Lean source, 3325467 relaxation leaves); each module was kernel-checked once when Lake built it; no independent replay of the build output (e.g. lean4checker) and no clean-room rebuild has been done.
- The far-field engine and the generators are untrusted floating-point/heuristic tooling; every certificate is re-checked by the Lean kernel.
- The candidate layout is the one supplied in the research handoff; citation metadata pending.
- Not yet reviewed by the researchers (AXIOM-AUDITED, not RESEARCH-REVIEWED).
