import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul

open scoped BigOperators

abbrev PronkoSpinWord (N : ℕ) := Fin N → Bool

abbrev PronkoSpinOperator (N : ℕ) :=
  Matrix (PronkoSpinWord N) (PronkoSpinWord N) ℂ

noncomputable def pronkoSpinZ (N : ℕ) : PronkoSpinOperator N :=
  Matrix.diagonal fun word =>
    (∑ k : Fin N, if word k then (1 : ℂ) else 0) - (N : ℂ) / 2

def pronkoCommutator {N : ℕ} (X Y : PronkoSpinOperator N) : PronkoSpinOperator N :=
  X * Y - Y * X

/-- The chain length for rank `r + 2`. Odd chains have type B, and even chains have type C. -/
def pronkoChainLength (r : ℕ) (odd : Bool) : ℕ :=
  if odd then 2 * (r + 2) - 1 else 2 * (r + 2)

/-- The Cartan entry in row `i` and column `j`, acting by `[hᵢ,eⱼ] = Aᵢⱼ eⱼ`. -/
noncomputable def pronkoCartan {r : ℕ} (odd : Bool) (i j : Fin (r + 2)) : ℂ :=
  (if j = i then 2 else 0) -
  (if h : i.val + 1 < r + 2 then
    if j = ⟨i.val + 1, h⟩ then
      if odd = true ∧ i.val + 2 = r + 2 then 2 else 1
    else 0
   else 0) -
  (if 0 < i.val then
    if j = ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ then
      if odd = false ∧ i.val + 1 = r + 2 then 2 else 1
    else 0
   else 0)

/-- The first coefficient in any central decomposition in the paper's ordered basis.
The raising generators in (4.2) have spin grade +1. -/
def wishpool_target_prop : Prop :=
  ∀ (r : ℕ) (odd : Bool), let N := pronkoChainLength r odd
    4 ≤ N →
    ∀ (e h : Fin (r + 2) → PronkoSpinOperator N) (α : Fin (r + 2) → ℂ),
      (∀ j, e j ≠ 0) →
      (∀ j, pronkoCommutator (pronkoSpinZ N) (e j) = e j) →
      (∀ i j, pronkoCommutator (h i) (e j) = pronkoCartan odd i j • e j) →
      (∀ j, pronkoCommutator (pronkoSpinZ N - ∑ i, α i • h i) (e j) = 0) →
      α 0 = (N : ℂ) / 2
