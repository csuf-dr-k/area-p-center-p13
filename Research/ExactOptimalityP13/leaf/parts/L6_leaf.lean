-- Ported from Research/ExactOptimalityP16/leaf/parts/L6_leaf.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): soundness of the relaxation leaf

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

theorem stp_sound {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C) {F : List Fc}
    (hF : ∀ f ∈ F, FcOK C ρ f) (s : Stp) (h : s.ok B F = true) : FcOK C ρ (s.out B) := by
  cases s with
  | fix px py f => exact fix_sound hC hB h
  | mid i j => exact mid_sound hC hB h
  | side d => exact side_sound hC hB hF h
  | tip d => exact tip_sound hC hB hF h

lemma cons_ok {C : ℕ → Pt} {ρ : ℝ} {F : List Fc} (hF : ∀ f ∈ F, FcOK C ρ f) {g : Fc} (hg : FcOK C ρ g) :
    ∀ f ∈ g :: F, FcOK C ρ f := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hg
  · exact hF f hf

theorem chkL_sound {B : List Q4} {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) (hB : BoxOK B C) :
    ∀ (c : LC) (F : List Fc), (∀ f ∈ F, FcOK C ρ f) → chkL B c F = true → False := by
  intro c
  induction c with
  | dual W => intro F hF h; exact dual_sound hC hB hF h
  | step s c ih =>
    intro F hF h
    rw [chkL, bif_and] at h
    exact ih _ (cons_ok hF (stp_sound hC hB hF s h.1)) h.2
  | split q c1 c2 ih1 ih2 =>
    intro F hF h
    have hg := getF_ok hF q
    rw [chkL] at h
    generalize F.getD q default = g at h hg
    obtain ⟨b, cs, al⟩ := g
    cases al with
    | nil => exact absurd h Bool.false_ne_true
    | cons a l =>
      have h' : (bif chkL B c1 (⟨b, a :: cs, []⟩ :: F) then chkL B c2 (mkF b cs l :: F) else false) = true := h
      clear h
      rw [bif_and] at h'
      obtain ⟨P, hP, hb, hc, hal⟩ := hg
      rcases hal with hal | ⟨k, hk, hk16, hd⟩
      · exact absurd hal (List.cons_ne_nil _ _)
      · rcases List.mem_cons.mp hk with e | hk
        · have g1 : FcOK C ρ ⟨b, a :: cs, []⟩ := by
            refine ⟨P, hP, hb, ?_, Or.inl rfl⟩
            intro m hm
            rcases List.mem_cons.mp hm with e' | hm
            · rw [e', ← e]; exact ⟨hk16, hd⟩
            · exact hc m hm
          exact ih1 _ (cons_ok hF g1) h'.1
        · exact ih2 _ (cons_ok hF (mkF_ok P hP hb hc ⟨k, hk, hk16, hd⟩)) h'.2

lemma ancP_mem {k : ℕ} (hk : k < 12) : ancP k ∈ SQ := by
  have h : ∀ k < 12, (ancN.getD k (0, 0)).1 ≤ SC ∧ (ancN.getD k (0, 0)).2 ≤ SC := by decide
  obtain ⟨h1, h2⟩ := h k hk
  refine ⟨Nat.cast_nonneg _, ?_, Nat.cast_nonneg _, ?_⟩ <;> simp only [ancP]
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem ancF_ok {C : ℕ → Pt} {ρ : ℝ} (hC : Cfg C ρ) : ∀ f ∈ ancF, FcOK C ρ f := by
  have key : ∀ k, k < 12 → FcOK C ρ ⟨⟨(ancN.getD k (0, 0)).1, (ancN.getD k (0, 0)).1, (ancN.getD k (0, 0)).2,
      (ancN.getD k (0, 0)).2⟩, [k], []⟩ := by
    intro k hk
    refine ⟨ancP k, ancP_mem hk, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_, Or.inl rfl⟩
    intro m hm
    rw [List.mem_singleton] at hm
    subst hm; exact ⟨by omega, hC.anc m hk⟩
  intro f hf
  simp only [ancF, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 0 (by norm_num)
  · exact key 1 (by norm_num)
  · exact key 2 (by norm_num)
  · exact key 3 (by norm_num)
  · exact key 4 (by norm_num)
  · exact key 5 (by norm_num)
  · exact key 6 (by norm_num)
  · exact key 7 (by norm_num)
  · exact key 8 (by norm_num)
  · exact key 9 (by norm_num)
  · exact key 10 (by norm_num)
  · exact key 11 (by norm_num)

end P13.FF
