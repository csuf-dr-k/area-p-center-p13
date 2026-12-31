-- Ported from Research/ExactOptimalityP13/parts/M_reduce.lean by generators/port_reduce.py, 2026-12-24.
/-!
# Reduction of the lower bound (L) to the far-field statement (FF); conditional main theorem

Ported from `Research/ExactOptimalityP13/parts/M_reduce.lean` (own earlier code; that file copies p = 9, 11, 12).
For a covering `Cover Q F r` with `r < R13`:

* **projection**: clamping the centers to `Q` keeps the covering (`clamp01`, `proj`, `proj_mem`, `sqd_proj_le`);
* **anchor labeling**: twelve anchors (those of `data/anchors.json` rounded to multiples of `1/100000`) are pairwise at
  squared distance `≥ 1511088889 / 10^10 > 4 r²`, so twelve distinct centers cover them; after relabeling, center
  `k < 12` covers anchor `k` and the one remaining center gets the free label `12` (`LCover`);
* **inversion normalization**: the anchor set is invariant under the central inversion `(x, y) ↦ (1 - x, 1 - y)`, with
  the relabeling `pI` (kernel-checked); so the free center `12` can be put in the half square `x ≤ 1/2`;
* **near field**: `FarField` asserts that every such normalized labeled covering with `r < R13` is, after one of
  the eight symmetries of the square and a surjective relabeling, in the near-field box `NB`; there `NF` gives
  `t* ≤ r²`.

`L_of_FF : FarField → LowerBound` and `FF_of_L : LowerBound → FarField`, so `FarField` is exactly the remaining gap.
The main theorem is proved here only **conditionally** on `FarField` (an explicit hypothesis, not an axiom).
The candidate is not symmetric; no symmetry of competitors is assumed anywhere.

No `sorry`, no `admit`, no `axiom`, no `native_decide`.
-/

namespace P13

/-! ## The lower bound and its consequences (from (U), (N1)) -/

/-- **(L)** Every thirteen-disk covering of `Q` (centers unrestricted) has radius at least `R13`. -/
def LowerBound : Prop := ∀ (F : Fin 13 → Pt) (r : ℝ), Cover Q F r → R13 ≤ r

/-- (U) and (L) give `rho 13 Q = R13`. -/
theorem rho_eq_of_L (hL : LowerBound) : rho 13 Q = R13 := by
  refine le_antisymm rho_le ?_
  obtain ⟨F, hF, hc⟩ := U
  exact le_csInf ⟨R13, F, hF, hc⟩ (fun r ⟨G, _, hG⟩ => hL G r hG)

/-- (U) and (L) give: `R13` is the least radius of a thirteen-disk covering of `Q` (centers unrestricted). -/
theorem isLeast_of_L (hL : LowerBound) : IsLeast {r : ℝ | ∃ F : Fin 13 → Pt, Cover Q F r} R13 := by
  obtain ⟨F, -, hc⟩ := U
  exact ⟨⟨F, hc⟩, fun r ⟨G, hG⟩ => hL G r hG⟩

/-- (N2): with (L), no finite subset of `Q` attains the 13-center radius of `Q`. -/
theorem N2_of_L (hL : LowerBound) (V : Finset Pt) (hV : ∀ v ∈ V, v ∈ Q) :
    rho 13 (V : Set Pt) < rho 13 Q := by
  rw [rho_eq_of_L hL]
  exact N1 V hV

/-! ## Projection onto the square (copied from `Research/ExactOptimalityP11/parts/M_reduce.lean`) -/

/-- Clamp a coordinate to `[0,1]`. -/
noncomputable def clamp01 (t : ℝ) : ℝ := max 0 (min t 1)

theorem clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clamp01_sq_le (x t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x - clamp01 t) ^ 2 ≤ (x - t) ^ 2 := by
  unfold clamp01
  rcases le_total t 1 with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total 0 t with h0 | h0
    · rw [max_eq_right h0]
    · rw [max_eq_left h0]
      nlinarith
  · rw [min_eq_right h1]
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    nlinarith

/-- Projection of a point onto `Q`. -/
noncomputable def proj (c : Pt) : Pt := (clamp01 c.1, clamp01 c.2)

theorem proj_mem (c : Pt) : proj c ∈ Q :=
  ⟨(clamp01_mem _).1, (clamp01_mem _).2, (clamp01_mem _).1, (clamp01_mem _).2⟩

theorem sqd_proj_le (x c : Pt) (hx : x ∈ Q) : sqd x (proj c) ≤ sqd x c := by
  obtain ⟨h1, h2, h3, h4⟩ := hx
  unfold sqd proj
  exact add_le_add (clamp01_sq_le _ _ h1 h2) (clamp01_sq_le _ _ h3 h4)

/-! ## Anchors -/

/-- The twelve anchors (labels `0 … 11`; the handoff anchors rounded to five digits); the free label `12` carries the unused value `(0, 0)`. -/
def anchorQ : Fin 13 → ℚ × ℚ :=
  ![(1, 66667 / 100000), (40000 / 100000, 1), (40000 / 100000, 33333 / 100000), (80000 / 100000, 33333 / 100000),
    (0, 33333 / 100000), (60000 / 100000, 66667 / 100000), (20000 / 100000, 66667 / 100000), (1, 0),
    (60000 / 100000, 0), (20000 / 100000, 0), (80000 / 100000, 1), (0, 1),
    (0, 0)]

/-- The anchors as points of the plane. -/
def anchor (k : Fin 13) : Pt := (((anchorQ k).1 : ℝ), ((anchorQ k).2 : ℝ))

theorem anchorQ_sep : ∀ i j : Fin 13, i.val < 12 → j.val < 12 → i ≠ j →
    (1511088889 / 10000000000 : ℚ) ≤ ((anchorQ i).1 - (anchorQ j).1) ^ 2 + ((anchorQ i).2 - (anchorQ j).2) ^ 2 := by
  decide +kernel

theorem anchorQ_in : ∀ k : Fin 13,
    0 ≤ (anchorQ k).1 ∧ (anchorQ k).1 ≤ 1 ∧ 0 ≤ (anchorQ k).2 ∧ (anchorQ k).2 ≤ 1 := by
  decide +kernel

theorem anchor_sep (i j : Fin 13) (hi : i.val < 12) (hj : j.val < 12) (hij : i ≠ j) :
    (1511088889 / 10000000000 : ℝ) ≤ sqd (anchor i) (anchor j) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (anchorQ_sep i j hi hj hij)
  push_cast at h
  unfold sqd anchor
  exact h

theorem anchor_mem (k : Fin 13) : anchor k ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := anchorQ_in k
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [anchor]
  · exact_mod_cast h1
  · exact_mod_cast h2
  · exact_mod_cast h3
  · exact_mod_cast h4

-- Reused from `Research/ExactOptimalityP9/parts/I_reduce.lean:103` (`same_disk`), via p = 11.
theorem same_disk (x y z : Pt) (B : ℝ) (hx : sqd x z ≤ B) (hy : sqd y z ≤ B) : sqd x y ≤ 4 * B := by
  unfold sqd at *
  nlinarith [sq_nonneg ((x.1 - z.1) + (y.1 - z.1)), sq_nonneg ((x.2 - z.2) + (y.2 - z.2))]

/-! ## Labeled coverings -/

/-- A labeled covering at radius `r`: centers in `Q`, covering `Q`, center `k` covering anchor `k` (`k < 12`). -/
structure LCover (r : ℝ) (G : Fin 13 → Pt) : Prop where
  nonneg : 0 ≤ r
  cov : ∀ x ∈ Q, ∃ i, sqd x (G i) ≤ r ^ 2
  anc : ∀ k : Fin 13, k.val < 12 → sqd (anchor k) (G k) ≤ r ^ 2
  memQ : ∀ i, G i ∈ Q

theorem LCover.cover {r : ℝ} {G : Fin 13 → Pt} (h : LCover r G) : Cover Q G r := ⟨h.nonneg, h.cov⟩

theorem card_anchored : (Finset.univ.filter (fun k : Fin 13 => k.val < 12)).card = 12 := by decide

/-- **Labeling.**  A covering at radius `r` with `4 r² < 1511088889 / 10^10` (unrestricted centers) yields a labeled
covering by the projected centers. -/
theorem label (F : Fin 13 → Pt) (r : ℝ) (hr : 4 * r ^ 2 < 1511088889 / 10000000000) (hc : Cover Q F r) :
    ∃ G : Fin 13 → Pt, LCover r G := by
  classical
  have hc' : ∀ x ∈ Q, ∃ i, sqd x (proj (F i)) ≤ r ^ 2 := fun x hx => by
    obtain ⟨i, hi⟩ := hc.2 x hx
    exact ⟨i, le_trans (sqd_proj_le x (F i) hx) hi⟩
  have hsel : ∀ k : Fin 13, ∃ i, sqd (anchor k) (proj (F i)) ≤ r ^ 2 := fun k => hc' _ (anchor_mem k)
  choose σ hσ using hsel
  have hinj : ∀ i j : Fin 13, i.val < 12 → j.val < 12 → σ i = σ j → i = j := by
    intro i j hi hj hij
    by_contra hne
    have h1 := hσ i
    have h2 := hσ j
    rw [← hij] at h2
    have h3 := same_disk _ _ _ _ h1 h2
    have h4 := anchor_sep i j hi hj hne
    linarith
  set A : Finset (Fin 13) := (Finset.univ.filter (fun k : Fin 13 => k.val < 12)).image σ with hA
  have hAcard : A.card = 12 := by
    rw [hA, Finset.card_image_of_injOn, card_anchored]
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    exact hinj i j hi hj hij
  have hBcard : Aᶜ.card = 1 := by
    rw [Finset.card_compl, hAcard, Fintype.card_fin]
  obtain ⟨e12, hB⟩ := Finset.card_eq_one.mp hBcard
  refine ⟨fun k => if k.val < 12 then proj (F (σ k)) else proj (F e12),
    hc.1, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hc' x hx
    by_cases hiA : i ∈ A
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hiA
      have hk' : k.val < 12 := (Finset.mem_filter.mp hk).2
      exact ⟨k, by simp only [hk', ite_true]; exact hi⟩
    · have hiB : i ∈ Aᶜ := Finset.mem_compl.mpr hiA
      rw [hB] at hiB
      rw [Finset.mem_singleton] at hiB
      subst hiB
      exact ⟨12, by simpa using hi⟩
  · intro k hk
    simp only [hk, ite_true]
    exact hσ k
  · intro i
    split_ifs
    · exact proj_mem _
    · exact proj_mem _

/-! ## The anchor stabilizer acting on labeled coverings -/

/-- Generic transfer of a labeled covering along an involutive isometry of the square (copied from
`Research/ExactOptimalityP11/parts/M_reduce.lean`, `lcover_map`; twelve anchors here). -/
theorem lcover_map (r : ℝ) (G : Fin 13 → Pt) (hG : LCover r G) (T : Pt → Pt) (π : Fin 13 → Fin 13)
    (hT : ∀ p q, sqd (T p) (T q) = sqd p q) (hTT : ∀ p, T (T p) = p) (hTQ : ∀ p ∈ Q, T p ∈ Q)
    (hππ : ∀ i, π (π i) = i) (hπa : ∀ k : Fin 13, k.val < 12 → (π k).val < 12)
    (hA : ∀ k : Fin 13, k.val < 12 → T (anchor (π k)) = anchor k) :
    LCover r (fun i => T (G (π i))) where
  nonneg := hG.nonneg
  cov := by
    intro x hx
    obtain ⟨i, hi⟩ := hG.cov (T x) (hTQ x hx)
    refine ⟨π i, ?_⟩
    show sqd x (T (G (π (π i)))) ≤ r ^ 2
    rw [hππ i]
    have h := hT x (T (G i))
    rw [hTT] at h
    rw [← h]
    exact hi
  anc := by
    intro k hk
    show sqd (anchor k) (T (G (π k))) ≤ r ^ 2
    rw [← hA k hk, hT]
    exact hG.anc _ (hπa k hk)
  memQ := fun i => hTQ _ (hG.memQ _)

/-- Central inversion `(x, y) ↦ (1 - x, 1 - y)`. -/
def cinv (p : Pt) : Pt := (1 - p.1, 1 - p.2)

/-- Relabeling of the anchors under `cinv`; the free label is fixed. -/
def pI : Fin 13 → Fin 13 := ![4, 8, 5, 6, 0, 2, 3, 11, 1, 10, 9, 7, 12]

theorem pI_inv : ∀ i, pI (pI i) = i := by decide
theorem pI_anc : ∀ k : Fin 13, k.val < 12 → (pI k).val < 12 := by decide

/-- The anchor set is invariant under the inversion (exact). -/
theorem pI_anchorQ : ∀ k : Fin 13, k.val < 12 →
    anchorQ (pI k) = (1 - (anchorQ k).1, 1 - (anchorQ k).2) := by
  decide +kernel

theorem lcover_cinv (r : ℝ) (G : Fin 13 → Pt) (hG : LCover r G) :
    LCover r (fun i => cinv (G (pI i))) :=
  lcover_map r G hG cinv pI (fun p q => by unfold sqd cinv; ring) (fun p => by unfold cinv; simp)
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [cinv] <;> linarith)
    pI_inv pI_anc
    (fun k hk => by
      unfold anchor
      rw [pI_anchorQ k hk]
      unfold cinv
      push_cast
      simp)

/-- **Inversion normalization.**  Every labeled covering has an image under the anchor stabilizer (with the induced
relabeling) whose free center `12` lies in the half square `x ≤ 1/2`. -/
theorem normalize (r : ℝ) (G : Fin 13 → Pt) (hG : LCover r G) :
    ∃ G' : Fin 13 → Pt, LCover r G' ∧ (G' 12).1 ≤ 1 / 2 := by
  have eT : pI 12 = 12 := by decide
  by_cases h : (G 12).1 ≤ 1 / 2
  · exact ⟨G, hG, h⟩
  · refine ⟨_, lcover_cinv r G hG, ?_⟩
    show (cinv (G (pI 12))).1 ≤ 1 / 2
    rw [eT]
    unfold cinv
    dsimp only
    linarith

/-! ## The eight symmetries of the square -/

/-- The symmetries of the square: identity, `x ↦ 1 - x`, `y ↦ 1 - y`, inversion, swap, the two quarter turns and
the antidiagonal reflection. -/
def symm (t : Fin 8) (p : Pt) : Pt :=
  ![p, (1 - p.1, p.2), (p.1, 1 - p.2), (1 - p.1, 1 - p.2), (p.2, p.1), (1 - p.2, p.1), (p.2, 1 - p.1),
    (1 - p.2, 1 - p.1)] t

/-- Inverse symmetry index (the quarter turns `5`, `6` are inverse to each other). -/
def symInv : Fin 8 → Fin 8 := ![0, 1, 2, 3, 4, 6, 5, 7]

theorem symm_sqd (t : Fin 8) (p q : Pt) : sqd (symm t p) (symm t q) = sqd p q := by
  fin_cases t <;> simp [symm, sqd] <;> ring

theorem symm_inv (t : Fin 8) (p : Pt) : symm t (symm (symInv t) p) = p := by
  fin_cases t <;> simp [symm, symInv]

theorem symm_mem (t : Fin 8) (p : Pt) (hp : p ∈ Q) : symm t p ∈ Q := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  fin_cases t <;> simp only [symm, Q, Set.mem_ofPred_eq] <;> simp <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A symmetry of the square with a surjective relabeling keeps a covering of `Q`. -/
theorem cover_symm (G : Fin 13 → Pt) (r : ℝ) (hc : Cover Q G r) (t : Fin 8) (π : Fin 13 → Fin 13)
    (hπ : Function.Surjective π) : Cover Q (fun i => symm t (G (π i))) r := by
  refine ⟨hc.1, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hc.2 (symm (symInv t) x) (symm_mem _ _ hx)
  obtain ⟨i, rfl⟩ := hπ j
  refine ⟨i, ?_⟩
  have h := symm_sqd t (symm (symInv t) x) (G (π i))
  rw [symm_inv] at h
  show sqd x (symm t (G (π i))) ≤ r ^ 2
  rw [h]
  exact hj

/-! ## The far-field statement and the reduction -/

/-- **(FF)** The far-field statement: every labeled covering at radius `r < R13` whose free center `12` is
normalized (`x ≤ 1/2`) is, after one of the eight symmetries of the square and a surjective relabeling,
in the near-field box `NB` (half-width `1/160` around the dyadic candidate centers, handoff labels). -/
def FarField : Prop :=
  ∀ (r : ℝ) (G : Fin 13 → Pt), LCover r G → r < R13 → (G 12).1 ≤ 1 / 2 →
    ∃ (t : Fin 8) (π : Fin 13 → Fin 13), Function.Surjective π ∧ (fun i => symm t (G (π i))) ∈ NB

/-- **Reduction.**  The far-field statement implies the lower bound (L). -/
theorem L_of_FF (hFF : FarField) : LowerBound := by
  intro F r hc
  by_contra hlt0
  have hlt : r < R13 := not_le.mp hlt0
  have hr0 : 0 ≤ r := hc.1
  have hR := R13_bracket.2
  have hr : 4 * r ^ 2 < 1511088889 / 10000000000 := by nlinarith
  obtain ⟨G, hG⟩ := label F r hr hc
  obtain ⟨G', hG', h1⟩ := normalize r G hG
  obtain ⟨t, π, hπ, hNB⟩ := hFF r G' hG' hlt h1
  have hrt : rt ≤ r ^ 2 := NF _ hNB r (cover_symm G' r hG'.cover t π hπ)
  have hle : R13 ≤ r := by
    have e : R13 = Real.sqrt rt := rfl
    rw [e, ← Real.sqrt_sq hr0]
    exact Real.sqrt_le_sqrt hrt
  linarith

/-- Conversely (L) implies (FF) (vacuously): `FarField` is exactly the remaining gap. -/
theorem FF_of_L (hL : LowerBound) : FarField := by
  intro r G hG hr _
  exact absurd (hL G r hG.cover) (not_le.mpr hr)

theorem FF_iff_L : FarField ↔ LowerBound := ⟨L_of_FF, FF_of_L⟩

/-- **Conditional main theorem.**  The far-field statement (FF) gives the exact value `rho 13 Q = R13`, that `R13`
is the least radius of a thirteen-disk covering of `Q` (centers unrestricted), and finite non-attainment (N2). -/
theorem main_of_FF (hFF : FarField) :
    rho 13 Q = R13 ∧ IsLeast {r : ℝ | ∃ F : Fin 13 → Pt, Cover Q F r} R13 ∧
      ∀ V : Finset Pt, (∀ v ∈ V, v ∈ Q) → rho 13 (V : Set Pt) < rho 13 Q :=
  ⟨rho_eq_of_L (L_of_FF hFF), isLeast_of_L (L_of_FF hFF), N2_of_L (L_of_FF hFF)⟩

end P13
