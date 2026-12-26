# Finite non-attainment for p = 13

Milestone `nonattainment/20261225T161046Z-v1` (tag `proof/nonattainment/20261225T161046Z-v1`), problem `area-p-center-p13`.

## Statement

Q = [0,1]^2 (closed); Pt = R x R; sqd = squared Euclidean distance; Cover S F r := 0 <= r and every v in S has some i with sqd v (F i) <= r^2 (closed disks, repeated centers allowed); rho p S := sInf {r | exists F : Fin p -> Pt, (forall i, F i in Q) and Cover S F r}; R13 := sqrt of the t-coordinate (index 26) of the unique root, in an explicit rational box Bx (half-width 10^-35), of the exact 106-variable degree-2 algebraic system of the handoff encoding an asymmetric thirteen-disk layout (19431237143171902878/10^20 < R13 < 19431237143171902879/10^20). Theorem (non-attainment, with the full claim register): for every finite set V of points of Q (including the empty set), rho 13 V < R13 and rho 13 V < rho 13 Q; together with the existence and uniqueness of the root in Bx and the bracket of R13, the covering of Q at R13 with centers in Q, the lower bound (L), rho 13 Q = R13 and IsLeast {r | exists F, Cover Q F r} R13.

## Scope

Proved: (N1) rho 13 V < R13 and (N2) rho 13 V < rho 13 Q for every finite V contained in Q, as part of P13.p13_claims, which also states (C0), the bracket, (U), (L), rho 13 Q = R13 and IsLeast. Not claimed: anything about infinite proper subsets of Q.

## Formal declarations

| Declaration | File | Observed axioms |
|---|---|---|
| `P13.p13_claims` | `Research/ExactOptimalityP13/cert/P13Cert/Final.lean` | propext, Classical.choice, Quot.sound |

Elaborated types (`#check`):

```
P13.p13_claims : (∃! z, z ∈ P13.Bx ∧ P13.sysR z = 0) ∧
  (19431237143171902878 / 10 ^ 20 < P13.R13 ∧ P13.R13 < 19431237143171902879 / 10 ^ 20) ∧
    (∃ F, (∀ (i : Fin 13), F i ∈ P13.Q) ∧ P13.Cover P13.Q F P13.R13) ∧
      (∀ (F : Fin 13 → P13.Pt) (r : ℝ), P13.Cover P13.Q F r → P13.R13 ≤ r) ∧
        P13.rho 13 P13.Q = P13.R13 ∧
          IsLeast {r | ∃ F, P13.Cover P13.Q F r} P13.R13 ∧
            (∀ (V : Finset P13.Pt), (∀ v ∈ V, v ∈ P13.Q) → P13.rho 13 ↑V < P13.R13) ∧
              ∀ (V : Finset P13.Pt), (∀ v ∈ V, v ∈ P13.Q) → P13.rho 13 ↑V < P13.rho 13 P13.Q
```

## Fidelity assessment

Lean statement (#check P13.p13_claims): (exists! z : Fin 106 -> R, z in Bx and sysR z = 0) and (19431237143171902878/10^20 < R13 and R13 < 19431237143171902879/10^20) and (exists F, (forall i : Fin 13, F i in Q) and Cover Q F R13) and (forall (F : Fin 13 -> Pt) (r : R), Cover Q F r -> R13 <= r) and rho 13 Q = R13 and IsLeast {r | exists F, Cover Q F r} R13 and (forall V : Finset Pt, (forall v in V, v in Q) -> rho 13 V < R13) and (forall V : Finset Pt, (forall v in V, v in Q) -> rho 13 V < rho 13 Q). Matches the frozen claim line by line: finite V as Finset including the empty set, strict inequalities for N1 and N2, non-strict for U and L; no hypotheses (REPORT section 9).

## Proof status

VERIFIED_STANDARD_FOUNDATIONS; reproducibility at snapshot: DEVELOPMENT_VERIFIED (not a clean-room test).

## Known limitations

- The far field rests on 4916 generated certificate modules plus Base, Check and Final (4919 files, 10557074329 bytes of Lean source, 3325467 relaxation leaves); each module was kernel-checked once when Lake built it; no independent replay of the build output (e.g. lean4checker) and no clean-room rebuild has been done.
- The far-field engine and the generators are untrusted floating-point/heuristic tooling; every certificate is re-checked by the Lean kernel.
- The candidate layout is the one supplied in the research handoff; citation metadata pending.
- Not yet reviewed by the researchers (AXIOM-AUDITED, not RESEARCH-REVIEWED).
