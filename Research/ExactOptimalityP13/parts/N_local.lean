/-!
# Local claims of the p = 13 project, collected

One theorem that lists everything proved without the far field, so that one axiom audit covers all of it.
-/

namespace P13

/-- **Local claims.**  (C0) the root system has a unique root in `Bx`; the bracket of `R13`; (U) the candidate covers `Q`
at `R13` with centers in `Q`; hence `rho 13 Q ≤ R13`; (NF) every covering by centers in the near-field box has
`t* ≤ r²`; (N1) every finite `V ⊆ Q` has `rho 13 V < R13`; the far-field statement is equivalent to the lower bound (L),
and it implies the main theorem.  The last item is conditional: `FarField` is a hypothesis there. -/
theorem p13_local :
    (∃! z : Fin 106 → ℝ, z ∈ Bx ∧ sysR z = 0) ∧
    ((19431237143171902878 / 10 ^ 20 : ℝ) < R13 ∧ R13 < 19431237143171902879 / 10 ^ 20) ∧
    (∃ F : Fin 13 → Pt, (∀ i, F i ∈ Q) ∧ Cover Q F R13) ∧
    rho 13 Q ≤ R13 ∧
    (∀ G ∈ NB, ∀ r : ℝ, Cover Q G r → rt ≤ r ^ 2) ∧
    (∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 13 (V : Set Pt) < R13) ∧
    (FarField ↔ LowerBound) ∧
    (FarField → rho 13 Q = R13 ∧ IsLeast {r : ℝ | ∃ F : Fin 13 → Pt, Cover Q F r} R13 ∧
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 13 (V : Set Pt) < rho 13 Q) :=
  ⟨C0, R13_bracket, U, rho_le, NF, N1, FF_iff_L, main_of_FF⟩

end P13
