-- Ported from Research/ExactOptimalityP16/parts/C_rdefs.lean by generators/port_local.py, 2026-12-24. 67 -> 106 variables, 7 -> 11 row blocks.
/-!
# Claim C0: the 106-variable system has exactly one solution in the box

Newton-type contraction `Phi x = x - B sys(x)` on the closed sup-norm box `Bx` (center `mL / 10^40`,
half-width `10^-35`), with the integer data of `C_rootdata.lean`.  Structure as in
`Research/ExactOptimalityP11/parts/C_root.lean` (Banach fixed point via `ContractingWith`), but the
estimates are generic (`C_qpoly.lean`) and every numerical inequality is a kernel-checked integer
computation:

* `chkA`: `‖I - B J0‖∞ + 10^-35 ‖B‖·(deviation weights) ≤ q = 10^-10` (contraction on the box);
* `chkC`: `‖I - J0 B‖∞ ≤ 10^-9` (so `B` is injective);
* `chkR`: `‖B sys(center)‖∞ ≤ 10^-40` (residual), and `q·10^-35 + 10^-40 ≤ 10^-35`.
-/

namespace P13

/-! ## Data access -/

def mN (n : ℕ) : ℤ := mL.getD n 0
def bN (i k : ℕ) : ℤ := (BL.getD i []).getD k 0
def JN (k l : ℕ) : ℤ := (JL.getD k []).getD l 0
def Pr (k : ℕ) : List QT := PrL.getD k []

lemma mL_len : mL.length = 106 := by decide +kernel

lemma mN_ge (n : ℕ) (h : 106 ≤ n) : mN n = 0 := by
  unfold mN; rw [List.getD_eq_default]; rw [mL_len]; exact h

/-! ## Kernel-checked integer certificates -/

/-- Row `i` of `|I - B J0|` summed, scaled by `10^52`. -/
def rowA (i : ℕ) : ℤ :=
  ((List.range 106).map fun l =>
    |(if i = l then (10 : ℤ) ^ 52 else 0) - ((List.range 106).map fun k => bN i k * JN k l).sum|).sum

/-- Row `i` of `|B|` weighted by the total deviation weights, scaled by `10^12`. -/
def rowB (i : ℕ) : ℤ := ((List.range 106).map fun k => |bN i k| * qds (Pr k)).sum

/-- Row `i` of `|I - J0 B|` summed, scaled by `10^52`. -/
def rowC (i : ℕ) : ℤ :=
  ((List.range 106).map fun l =>
    |(if i = l then (10 : ℤ) ^ 52 else 0) - ((List.range 106).map fun k => JN i k * bN k l).sum|).sum

/-- Row `i` of `B sys(center)`, scaled by `10^92`. -/
def resN (i : ℕ) : ℤ := ((List.range 106).map fun k => bN i k * qevN mN (10 ^ 40) (Pr k)).sum

def chkOK : Bool := (List.range 106).all fun k => qok 106 (Pr k)
def chkJ : Bool := (List.range 106).all fun k => (List.range 106).all fun l =>
  decide (JN k l = qslN mN (10 ^ 40) l (Pr k))
def chkA : Bool := (List.range 106).all fun i => decide (rowA i + 10 ^ 5 * rowB i ≤ 10 ^ 42)
def chkC : Bool := (List.range 106).all fun i => decide (rowC i ≤ 10 ^ 43)
def chkR : Bool := (List.range 106).all fun i => decide (|resN i| ≤ 10 ^ 52)

/-- Rows `10 a … 10 a + 9` (below `106`): the matrix checks are split into eleven independent row blocks. -/
def blk (a : ℕ) : List ℕ := (List.range 106).filter fun n => n / 10 == a

/-- Block-wise checks give the check for all rows. -/
lemma all_of_blk {p : ℕ → Bool} (h : ∀ a < 11, (blk a).all p = true) : (List.range 106).all p = true := by
  rw [List.all_eq_true]
  intro n hn
  have hn' : n < 106 := List.mem_range.1 hn
  have h1 := h (n / 10) (by omega)
  rw [List.all_eq_true] at h1
  exact h1 n (by simp [blk, hn'])

def chkJb (a : ℕ) : Bool := (blk a).all fun k => (List.range 106).all fun l =>
  decide (JN k l = qslN mN (10 ^ 40) l (Pr k))
def chkAb (a : ℕ) : Bool := (blk a).all fun i => decide (rowA i + 10 ^ 5 * rowB i ≤ 10 ^ 42)
def chkCb (a : ℕ) : Bool := (blk a).all fun i => decide (rowC i ≤ 10 ^ 43)

end P13
