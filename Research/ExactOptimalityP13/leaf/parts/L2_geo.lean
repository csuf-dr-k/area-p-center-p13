-- Ported from Research/ExactOptimalityP16/leaf/parts/L2_geo.lean by leaf/port_leaf.py, 2026-12-24.
/-!
# Far-field checker (p = 13): geometry in scaled coordinates

The centers are given as `C : ℕ → Pt` (indices below `13`) in the square `SQ = [0, SC]²`, and `ρ` is the scaled squared
radius (`Cfg`).  Gap tests of boxes (`far4_sound`, …), limit coverage (`forcedS`), chord ends (`chordS`), lens tips
(`lensS`) and the symmetries of the square.

`forcedS`, `chordS`, `lensS`, `far_of_lt`, `far_of_exit`, `ev_unitS` are adapted from
`Research/ExactOptimalityP12/leaf/parts/N_gen.lean` (`forced`, `chord_end_h`, `lens_tip`, …) and `Tr` from `L2_geo.lean`
there (own code), restated for the square `[0, SC]²` and a squared radius `ρ`.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13.FF

open Set Filter Topology

/-! ## Booleans and casts -/

lemma bif_and {c x : Bool} : (bif c then x else false) = true ↔ c = true ∧ x = true := by cases c <;> simp
lemma bif_or {c x : Bool} : (bif c then true else x) = true ↔ c = true ∨ x = true := by cases c <;> simp

lemma bif_false {c x : Bool} : (bif c then true else x) = false ↔ c = false ∧ x = false := by cases c <;> simp
lemma beq_ne {a b : ℕ} (h : ¬ a = b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

lemma SC_pos : (0 : ℝ) < (SC : ℝ) := by norm_num [SC]

/-! ## The scaled configuration -/

/-- The square `[0, SC]²`. -/
def SQ : Set Pt := {x | 0 ≤ x.1 ∧ x.1 ≤ (SC : ℝ) ∧ 0 ≤ x.2 ∧ x.2 ≤ (SC : ℝ)}

/-- Scaled anchor `k`. -/
def ancP (k : ℕ) : Pt := (((ancN.getD k (0, 0)).1 : ℝ), ((ancN.getD k (0, 0)).2 : ℝ))

/-- A normalized labeled covering in scaled coordinates, with `ρ = SC² r²` in the range of the far field. -/
structure Cfg (C : ℕ → Pt) (ρ : ℝ) : Prop where
  cov : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ
  mem : ∀ k, k < 13 → C k ∈ SQ
  lo : (RLN : ℝ) ≤ ρ
  hi : ρ ≤ (T2N : ℝ)
  anc : ∀ k, k < 12 → sqd (ancP k) (C k) ≤ ρ
  tri : 2 * (C 12).1 ≤ (SC : ℝ)

/-- The point lies in the box. -/
def InQ (q : Q4) (P : Pt) : Prop := (q.x0 : ℝ) ≤ P.1 ∧ P.1 ≤ (q.x1 : ℝ) ∧ (q.y0 : ℝ) ≤ P.2 ∧ P.2 ≤ (q.y1 : ℝ)

/-- The box list contains the centers. -/
def BoxOK (B : List Q4) (C : ℕ → Pt) : Prop := B.length = 13 ∧ ∀ k, k < 13 → InQ (gB B k) (C k)

/-! ## Gap tests -/

lemma sub_cast_le {a b : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h : (a : ℝ) - b ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with h' | h'
  · rw [Nat.cast_sub h']; exact h
  · rw [Nat.sub_eq_zero_of_le h']; simpa using h0

lemma sub_cast_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h' | h'
  · rw [Nat.cast_sub h']
  · rw [Nat.sub_eq_zero_of_le h']; have : (a : ℝ) ≤ b := by exact_mod_cast h'
    push_cast; linarith

lemma gap_sq (X0 X1 a0 a1 : ℕ) (u v : ℝ) (h1 : X0 = 0 ∨ (X0 : ℝ) ≤ u) (h2 : u ≤ X1) (h3 : (a0 : ℝ) ≤ v)
    (h4 : v ≤ a1) : (((X0 - a1) + (a0 - X1) : ℕ) : ℝ) ^ 2 ≤ (u - v) ^ 2 := by
  have key : (((X0 - a1) + (a0 - X1) : ℕ) : ℝ) ≤ |u - v| := by
    push_cast
    have g2 : ((a0 - X1 : ℕ) : ℝ) ≤ |u - v| := sub_cast_le (abs_nonneg _) (le_trans (by linarith) (neg_le_abs (u - v)))
    rcases le_total X0 a1 with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add]
      exact g2
    · rcases h1 with rfl | h1
      · rw [Nat.zero_sub, Nat.cast_zero, zero_add]
        exact g2
      · have h' : (a1 : ℝ) ≤ X0 := by exact_mod_cast h
        have h5 : a0 ≤ X1 := by
          have : (a0 : ℝ) ≤ X1 := by linarith
          exact_mod_cast this
        rw [Nat.sub_eq_zero_of_le h5, Nat.cast_zero, add_zero]
        exact sub_cast_le (abs_nonneg _) (le_trans (by linarith) (le_abs_self (u - v)))
  have h0 : (0 : ℝ) ≤ (((X0 - a1) + (a0 - X1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← sq_abs (u - v)]
  exact pow_le_pow_left₀ h0 key 2

/-- The point lies in the box, where a lower bound `0` says nothing. -/
def InW (X0 X1 Y0 Y1 : ℕ) (P : Pt) : Prop :=
  (X0 = 0 ∨ (X0 : ℝ) ≤ P.1) ∧ P.1 ≤ (X1 : ℝ) ∧ (Y0 = 0 ∨ (Y0 : ℝ) ≤ P.2) ∧ P.2 ≤ (Y1 : ℝ)

lemma far4_soundW {X0 X1 Y0 Y1 ρ : ℕ} {q : Q4} (h : far4 X0 X1 Y0 Y1 ρ q = true) {P c : Pt}
    (hP : InW X0 X1 Y0 Y1 P) (hc : InQ q c) : (ρ : ℝ) < sqd P c := by
  have h1 : ρ < ((X0 - q.x1) + (q.x0 - X1)) ^ 2 + ((Y0 - q.y1) + (q.y0 - Y1)) ^ 2 := by
    simpa [far4] using h
  have h2 : (ρ : ℝ) < (((X0 - q.x1) + (q.x0 - X1) : ℕ) : ℝ) ^ 2 + (((Y0 - q.y1) + (q.y0 - Y1) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h1
  obtain ⟨a1, a2, a3, a4⟩ := hP
  obtain ⟨b1, b2, b3, b4⟩ := hc
  have g1 := gap_sq X0 X1 q.x0 q.x1 P.1 c.1 a1 a2 b1 b2
  have g2 := gap_sq Y0 Y1 q.y0 q.y1 P.2 c.2 a3 a4 b3 b4
  unfold sqd
  linarith

lemma far4_sound {X0 X1 Y0 Y1 ρ : ℕ} {q : Q4} (h : far4 X0 X1 Y0 Y1 ρ q = true) {P c : Pt}
    (hP : InQ ⟨X0, X1, Y0, Y1⟩ P) (hc : InQ q c) : (ρ : ℝ) < sqd P c :=
  far4_soundW h ⟨Or.inr hP.1, hP.2.1, Or.inr hP.2.2.1, hP.2.2.2⟩ hc

lemma allFar_sound {X0 X1 Y0 Y1 ρ : ℕ} : ∀ {l : List Q4}, allFar X0 X1 Y0 Y1 ρ l = true →
    ∀ q ∈ l, far4 X0 X1 Y0 Y1 ρ q = true
  | [], _, q, hq => absurd hq (by simp)
  | a :: l, h, q, hq => by
    rw [allFar, bif_and] at h
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact allFar_sound h.2 q hq

lemma farBut_sound {X0 X1 Y0 Y1 ρ : ℕ} : ∀ {l : List Q4} {f : ℕ}, farBut X0 X1 Y0 Y1 ρ f l = true →
    ∀ m, m ≠ f → m < l.length → far4 X0 X1 Y0 Y1 ρ (l.getD m default) = true
  | [], _, _, m, _, hm => absurd hm (by simp)
  | a :: l, 0, h, m, hf, hm => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf
    have hn : n < l.length := by simpa using hm
    have : (a :: l).getD (n + 1) default = l[n] := by simp [List.getD, hn]
    rw [Nat.succ_eq_add_one, this]
    exact allFar_sound (by simpa [farBut] using h) _ (List.getElem_mem hn)
  | a :: l, f + 1, h, m, hf, hm => by
    rw [farBut, bif_and] at h
    cases m with
    | zero => simpa using h.1
    | succ n =>
      have := farBut_sound h.2 n (fun e => hf (by rw [e])) (by simpa using hm)
      simpa using this

lemma sift_sound {X0 X1 Y0 Y1 ρ : ℕ} : ∀ {l : List Q4}, ∀ q ∈ l,
    far4 X0 X1 Y0 Y1 ρ q = true ∨ q ∈ sift X0 X1 Y0 Y1 ρ l
  | [], q, hq => absurd hq (by simp)
  | a :: l, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq'
    · cases e : far4 X0 X1 Y0 Y1 ρ q
      · right; simp [sift, e]
      · left; rfl
    · rcases sift_sound q hq' with h | h
      · exact Or.inl h
      · right
        rw [sift]
        cases far4 X0 X1 Y0 Y1 ρ a
        · exact List.mem_cons_of_mem _ h
        · exact h

lemma rest_sound {sk : ℕ → Bool} : ∀ {l : List Q4} {k m : ℕ}, m < l.length → sk (k + m) = false →
    l.getD m default ∈ rest sk k l
  | [], _, _, h, _ => absurd h (by simp)
  | a :: l, k, 0, _, hs => by
    have hs' : sk k = false := by simpa using hs
    simp [rest, hs']
  | a :: l, k, m + 1, h, hs => by
    have h1 : l.getD m default ∈ rest sk (k + 1) l :=
      rest_sound (by simpa using h) (by rw [show k + 1 + m = k + (m + 1) by ring]; exact hs)
    have h2 : (a :: l).getD (m + 1) default = l.getD m default := by simp
    rw [h2, rest]
    cases sk k
    · exact List.mem_cons_of_mem _ h1
    · exact h1

lemma elemN_sound {k : ℕ} : ∀ {l : List ℕ}, elemN k l = true ↔ k ∈ l
  | [] => by simp [elemN]
  | a :: l => by
    rw [elemN, bif_or, elemN_sound, List.mem_cons]
    simp

/-! ## Small moves (adapted from `N_gen.lean`, p = 12) -/

theorem sqd_mv (z v w : Pt) (t : ℝ) :
    sqd (mv z v t) w = sqd z w + t * (2 * ((z.1 - w.1) * v.1 + (z.2 - w.2) * v.2) +
      t * (v.1 ^ 2 + v.2 ^ 2)) := by
  unfold sqd mv; ring

theorem continuous_sqd_mv (z v w : Pt) : Continuous fun t : ℝ => sqd (mv z v t) w := by
  unfold sqd mv; fun_prop

theorem far_of_lt (P v c : Pt) (s : ℝ) (h : s < sqd P c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < sqd (mv P v ε) c := by
  have hcont := (continuous_sqd_mv P v c).continuousAt (x := 0)
  have h0 : s < sqd (mv P v 0) c := by simpa [mv] using h
  exact (continuousAt_const.eventually_lt hcont h0).filter_mono nhdsWithin_le_nhds

theorem far_of_exit (P v c : Pt) (s : ℝ) (h : s ≤ sqd P c)
    (hd : 0 ≤ (P.1 - c.1) * v.1 + (P.2 - c.2) * v.2) (hv : 0 < v.1 ^ 2 + v.2 ^ 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < sqd (mv P v ε) c := by
  apply eventually_nhdsWithin_of_forall
  intro ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [sqd_mv]
  have h2 : 0 < 2 * ((P.1 - c.1) * v.1 + (P.2 - c.2) * v.2) + ε * (v.1 ^ 2 + v.2 ^ 2) := by
    nlinarith [mul_pos hε' hv]
  nlinarith [mul_pos hε' h2]

theorem ev_unitS (c d S : ℝ) (h0 : 0 < c ∨ (c = 0 ∧ 0 ≤ d)) (h1 : c < S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c + ε * d ∧ c + ε * d ≤ S := by
  have hc : Continuous fun ε : ℝ => c + ε * d := by fun_prop
  have e0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ c + ε * d := by
    rcases h0 with h | ⟨rfl, hd⟩
    · have h' : (fun _ : ℝ => (0 : ℝ)) 0 < (fun ε : ℝ => c + ε * d) 0 := by simpa using h
      exact ((continuousAt_const.eventually_lt hc.continuousAt h').filter_mono
        nhdsWithin_le_nhds).mono fun ε hε => hε.le
    · exact eventually_nhdsWithin_of_forall fun ε hε => by
        have : (0 : ℝ) < ε := hε
        nlinarith
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε * d ≤ S := by
    have h' : (fun ε : ℝ => c + ε * d) 0 < (fun _ : ℝ => S) 0 := by simpa using h1
    exact ((hc.continuousAt.eventually_lt continuousAt_const h').filter_mono
      nhdsWithin_le_nhds).mono fun ε hε => hε.le
  exact e0.and e1

/-- **Limit coverage.**  If the moved points `P + ε v` lie in the square and avoid, for small `ε > 0`, every disk outside
`A`, then a disk of `A` contains `P`. -/
theorem forcedS {C : ℕ → Pt} {ρ : ℝ} (hc : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ) (P v : Pt) (A : ℕ → Prop)
    (hQ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), mv P v ε ∈ SQ)
    (hfar : ∀ m, m < 13 → ¬ A m → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv P v ε) (C m)) :
    ∃ m, m < 13 ∧ A m ∧ sqd P (C m) ≤ ρ := by
  by_contra hne
  push Not at hne
  have hall : ∀ m : Fin 13, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv P v ε) (C m) := by
    intro m
    by_cases hm : A m
    · exact far_of_lt P v (C m) _ (hne m m.isLt hm)
    · exact hfar m m.isLt hm
  obtain ⟨ε, hεQ, hεf⟩ := (hQ.and (Filter.eventually_all.2 hall)).exists
  obtain ⟨m, hm16, hm⟩ := hc _ hεQ
  exact absurd hm (not_le.mpr (hεf ⟨m, hm16⟩))

/-! ## Chord ends on the side `y = 0` -/

theorem chordS (ρ t : ℝ) (c : Pt) (ht : sqd (t, 0) c ≤ ρ) :
    ∃ E : ℝ, t ≤ E ∧ c.1 ≤ E ∧ (E - c.1) ^ 2 = ρ - c.2 ^ 2 ∧ sqd (E, 0) c = ρ ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv (E, 0) (1, 0) ε) c := by
  unfold sqd at ht
  simp only at ht
  have harg : (t - c.1) ^ 2 ≤ ρ - c.2 ^ 2 := by nlinarith
  set w := Real.sqrt (ρ - c.2 ^ 2) with hw
  have hw2 : w ^ 2 = ρ - c.2 ^ 2 := Real.sq_sqrt (le_trans (sq_nonneg _) harg)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have htw : |t - c.1| ≤ w := Real.abs_le_sqrt harg
  have hsq : sqd (c.1 + w, 0) c = ρ := by unfold sqd; simp only; nlinarith
  refine ⟨c.1 + w, by linarith [le_abs_self (t - c.1)], by linarith, by ring_nf; linarith, hsq, ?_⟩
  apply far_of_exit _ _ _ _ hsq.ge
  · simp only; nlinarith
  · norm_num

/-! ## Lens tips -/

/-- Direction of the tip of the disks of `c`, `c'`. -/
def tipN (c c' : Pt) : Pt := (c'.2 - c.2, -(c'.1 - c.1))

/-- The point `M + μ n` (`M` the midpoint of `c c'`, `n = tipN c c'`). -/
noncomputable def tipL (μ : ℝ) (c c' : Pt) : Pt :=
  ((c.1 + c'.1) / 2 + μ * (c'.2 - c.2), (c.2 + c'.2) / 2 - μ * (c'.1 - c.1))

/-- `ℓ²`. -/
def ell (c c' : Pt) : ℝ := (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2

theorem lensS (ρ : ℝ) (c c' : Pt) (hl0 : 0 < ell c c') (hl : ell c c' ≤ 4 * ρ) :
    ∃ μ : ℝ, 0 ≤ μ ∧ μ ^ 2 * ell c c' = ρ - ell c c' / 4 ∧
      sqd (tipL μ c c') c = ρ ∧ sqd (tipL μ c c') c' = ρ ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv (tipL μ c c') (tipN c c') ε) c) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv (tipL μ c c') (tipN c c') ε) c') := by
  set l2 := ell c c' with hl2d
  have hl2 : l2 = (c'.1 - c.1) ^ 2 + (c'.2 - c.2) ^ 2 := rfl
  set μ := Real.sqrt (ρ / l2 - 1 / 4) with hμd
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hge : 0 ≤ ρ / l2 - 1 / 4 := by
    rw [sub_nonneg, le_div_iff₀ hl0]; linarith
  have hμ2 : μ ^ 2 = ρ / l2 - 1 / 4 := Real.sq_sqrt hge
  have hμl : μ ^ 2 * l2 = ρ - l2 / 4 := by rw [hμ2]; field_simp
  have hLc : sqd (tipL μ c c') c = ρ := by
    have e : sqd (tipL μ c c') c = l2 / 4 + μ ^ 2 * l2 := by
      unfold sqd tipL; simp only [hl2]; ring
    rw [e]; linarith
  have hLc' : sqd (tipL μ c c') c' = ρ := by
    have e : sqd (tipL μ c c') c' = l2 / 4 + μ ^ 2 * l2 := by
      unfold sqd tipL; simp only [hl2]; ring
    rw [e]; linarith
  have hn : 0 < (tipN c c').1 ^ 2 + (tipN c c').2 ^ 2 := by
    have e : (tipN c c').1 ^ 2 + (tipN c c').2 ^ 2 = l2 := by unfold tipN; simp only [hl2]; ring
    rw [e]; exact hl0
  refine ⟨μ, hμ0, hμl, hLc, hLc', ?_, ?_⟩
  · apply far_of_exit _ _ _ _ hLc.ge _ hn
    have e : ((tipL μ c c').1 - c.1) * (tipN c c').1 + ((tipL μ c c').2 - c.2) * (tipN c c').2 = μ * l2 := by
      unfold tipL tipN; simp only [hl2]; ring
    rw [e]; positivity
  · apply far_of_exit _ _ _ _ hLc'.ge _ hn
    have e : ((tipL μ c c').1 - c'.1) * (tipN c c').1 + ((tipL μ c c').2 - c'.2) * (tipN c c').2 = μ * l2 := by
      unfold tipL tipN; simp only [hl2]; ring
    rw [e]; positivity

/-- **Tip witness.**  An interior lens tip of the disks `i`, `j` that no disk outside `{i, j}` and `A` reaches lies in a
disk of `A`. -/
theorem tipS {C : ℕ → Pt} {ρ : ℝ} (hc : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ) (i j : ℕ) (A : List ℕ) (L n : Pt)
    (hL : 0 < L.1 ∧ L.1 < SC ∧ 0 < L.2 ∧ L.2 < SC)
    (hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv L n ε) (C i))
    (hj : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ρ < sqd (mv L n ε) (C j))
    (hsep : ∀ m, m < 13 → m ≠ i → m ≠ j → m ∉ A → ρ < sqd L (C m)) :
    ∃ a, a < 13 ∧ a ∈ A ∧ sqd L (C a) ≤ ρ := by
  refine forcedS hc L n (fun a => a ∈ A) ?_ ?_
  · filter_upwards [ev_unitS L.1 n.1 SC (Or.inl hL.1) hL.2.1, ev_unitS L.2 n.2 SC (Or.inl hL.2.2.1) hL.2.2.2]
      with ε a b
    exact ⟨a.1, a.2, b.1, b.2⟩
  · intro m hm hA
    by_cases hmi : m = i
    · subst hmi; exact hi
    · by_cases hmj : m = j
      · subst hmj; exact hj
      · exact far_of_lt _ _ _ _ (hsep m hm hmi hmj hA)

/-! ## Symmetries of the square -/

/-- `t ↦ SC - t` if `b`. -/
def flipR (b : Bool) (t : ℝ) : ℝ := if b then SC - t else t

/-- The symmetry acting on points. -/
def Tr.ap (T : Tr) (p : Pt) : Pt :=
  (flipR T.fx (if T.sw then p.2 else p.1), flipR T.fy (if T.sw then p.1 else p.2))

/-- Its inverse. -/
def Tr.inv (T : Tr) (q : Pt) : Pt :=
  if T.sw then (flipR T.fy q.2, flipR T.fx q.1) else (flipR T.fx q.1, flipR T.fy q.2)

lemma flipR_flipR (b : Bool) (t : ℝ) : flipR b (flipR b t) = t := by cases b <;> simp [flipR]

lemma Tr.ap_inv (T : Tr) (q : Pt) : T.ap (T.inv q) = q := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw <;> simp [Tr.ap, Tr.inv, flipR_flipR]

lemma flipR_sq (b : Bool) (s t : ℝ) : (flipR b s - flipR b t) ^ 2 = (s - t) ^ 2 := by
  cases b
  · simp [flipR]
  · simp only [flipR, ite_true]; ring

lemma Tr.sqd_ap (T : Tr) (p q : Pt) : sqd (T.ap p) (T.ap q) = sqd p q := by
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · simp only [Tr.ap, sqd, Bool.false_eq_true, ite_false, flipR_sq]
  · simp only [Tr.ap, sqd, ite_true, flipR_sq]; ring

lemma flipR_unit (b : Bool) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ SC) : 0 ≤ flipR b t ∧ flipR b t ≤ SC := by
  cases b
  · exact ⟨h0, h1⟩
  · simp only [flipR, ite_true]; constructor <;> linarith

lemma Tr.ap_mem (T : Tr) (p : Pt) (hp : p ∈ SQ) : T.ap p ∈ SQ := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨(flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2, (flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2⟩
  · exact ⟨(flipR_unit fx _ h3 h4).1, (flipR_unit fx _ h3 h4).2, (flipR_unit fy _ h1 h2).1, (flipR_unit fy _ h1 h2).2⟩

lemma Tr.inv_mem (T : Tr) (q : Pt) (hq : q ∈ SQ) : T.inv q ∈ SQ := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact ⟨(flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2, (flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2⟩
  · exact ⟨(flipR_unit fy _ h3 h4).1, (flipR_unit fy _ h3 h4).2, (flipR_unit fx _ h1 h2).1, (flipR_unit fx _ h1 h2).2⟩

/-- A covering is carried to a covering. -/
lemma Tr.cov (T : Tr) {C : ℕ → Pt} {ρ : ℝ} (hc : ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (C k) ≤ ρ) :
    ∀ P ∈ SQ, ∃ k, k < 13 ∧ sqd P (T.ap (C k)) ≤ ρ := by
  intro x hx
  obtain ⟨i, hi, h⟩ := hc (T.inv x) (T.inv_mem x hx)
  refine ⟨i, hi, ?_⟩
  have e := T.sqd_ap (T.inv x) (C i)
  rw [T.ap_inv] at e
  rw [e]; exact h

lemma flX_sound (b : Bool) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (flX b q) (flipR b p.1, p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · refine ⟨?_, ?_, h3, h4⟩
    · show ((SC - q.x1 : ℕ) : ℝ) ≤ SC - p.1
      exact sub_cast_le (by linarith [hp.2.1]) (by linarith)
    · show SC - p.1 ≤ ((SC - q.x0 : ℕ) : ℝ)
      exact le_trans (by linarith) (sub_cast_ge SC q.x0)

lemma flY_sound (b : Bool) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (flY b q) (p.1, flipR b p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · refine ⟨h1, h2, ?_, ?_⟩
    · show ((SC - q.y1 : ℕ) : ℝ) ≤ SC - p.2
      exact sub_cast_le (by linarith [hp.2.2.2]) (by linarith)
    · show SC - p.2 ≤ ((SC - q.y0 : ℕ) : ℝ)
      exact le_trans (by linarith) (sub_cast_ge SC q.y0)

lemma swQ_sound (b : Bool) (q : Q4) (p : Pt) (h : InQ q p) :
    InQ (swQ b q) (if b then p.2 else p.1, if b then p.1 else p.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h4, h1, h2⟩

lemma sw_mem (b : Bool) (p : Pt) (h : p ∈ SQ) : ((if b then p.2 else p.1, if b then p.1 else p.2) : Pt) ∈ SQ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases b
  · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h3, h4, h1, h2⟩

lemma Tr.box_sound (T : Tr) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (T.box q) (T.ap p) := by
  have m0 := sw_mem T.sw p hp
  have m1 : ((flipR T.fx (if T.sw then p.2 else p.1), if T.sw then p.1 else p.2) : Pt) ∈ SQ :=
    ⟨(flipR_unit _ _ m0.1 m0.2.1).1, (flipR_unit _ _ m0.1 m0.2.1).2, m0.2.2.1, m0.2.2.2⟩
  exact flY_sound T.fy _ _ (flX_sound T.fx _ _ (swQ_sound T.sw q p h) m0) m1

lemma Tr.ibox_sound (T : Tr) (q : Q4) (p : Pt) (h : InQ q p) (hp : p ∈ SQ) : InQ (T.ibox q) (T.inv p) := by
  have m1 : ((p.1, flipR T.fy p.2) : Pt) ∈ SQ :=
    ⟨hp.1, hp.2.1, (flipR_unit _ _ hp.2.2.1 hp.2.2.2).1, (flipR_unit _ _ hp.2.2.1 hp.2.2.2).2⟩
  have e := swQ_sound T.sw _ _ (flX_sound T.fx _ _ (flY_sound T.fy q p h hp) m1)
  obtain ⟨sw, fx, fy⟩ := T
  cases sw
  · exact e
  · exact e

end P13.FF
