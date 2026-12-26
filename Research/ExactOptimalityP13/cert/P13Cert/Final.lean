module

public import P13Cert.K0369

/-! # P13Cert.Final

The main theorems.
No `sorry`, no `admit`, no `axiom`, no `native_decide`. -/

@[expose] public section

/-! ===== part `generators/final.lean.in` (sha256 eef1fc40d3935327...) ===== -/

namespace P13

/-- **(FF)**, unconditional: the far-field statement. -/
theorem farField : FarField := FF.FF_of_good FF.root

/-- **(L)**, unconditional: thirteen closed disks of radius `r` (centers unrestricted) cover `Q` only if `R13 ≤ r`. -/
theorem lowerBound : LowerBound := L_of_FF farField

/-- **Exact optimality and finite non-attainment for `p = 13`.** -/
theorem p13_main :
    rho 13 Q = R13 ∧ IsLeast {r : ℝ | ∃ F : Fin 13 → Pt, Cover Q F r} R13 ∧
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 13 (V : Set Pt) < rho 13 Q :=
  main_of_FF farField

/-- **The frozen p = 13 claim register:** (C0) the root system has a unique root in `Bx`, and the bracket of `R13`;
(U) the candidate covers `Q` at `R13`; (L); `rho 13 Q = R13`; `R13` is the least covering radius (centers
unrestricted); (N1) `rho 13 V < R13` and (N2) `rho 13 V < rho 13 Q` for every finite `V ⊆ Q`. -/
theorem p13_claims :
    (∃! z : Fin 106 → ℝ, z ∈ Bx ∧ sysR z = 0) ∧
    ((19431237143171902878 / 10 ^ 20 : ℝ) < R13 ∧ R13 < 19431237143171902879 / 10 ^ 20) ∧
    (∃ F : Fin 13 → Pt, (∀ i, F i ∈ Q) ∧ Cover Q F R13) ∧
    (∀ (F : Fin 13 → Pt) (r : ℝ), Cover Q F r → R13 ≤ r) ∧
    rho 13 Q = R13 ∧
    IsLeast {r : ℝ | ∃ F : Fin 13 → Pt, Cover Q F r} R13 ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 13 (V : Set Pt) < R13) ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 13 (V : Set Pt) < rho 13 Q) :=
  ⟨C0, R13_bracket, U, lowerBound, p13_main.1, p13_main.2.1, N1, p13_main.2.2⟩

end P13

end
