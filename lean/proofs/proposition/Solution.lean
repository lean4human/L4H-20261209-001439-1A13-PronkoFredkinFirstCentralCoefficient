import Target
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

private noncomputable def rowWeight {r : ℕ} (odd : Bool) (j : Fin (r + 2)) : ℂ :=
  if odd = true ∧ j.val + 1 = r + 2 then 1 / 2 else 1

private theorem weightedRow {r : ℕ} {odd : Bool}
    (lengthOK : 4 ≤ pronkoChainLength r odd) (i : Fin (r + 2)) :
    ∑ j, pronkoCartan odd i j * rowWeight odd j = if i = 0 then 1 else 0 := by
  classical
  have hi := i.isLt
  have hfirst : i = 0 ↔ i.val = 0 := by
    constructor
    · intro h
      simp [h]
    · intro h
      exact Fin.ext h
  simp only [pronkoCartan, sub_mul, Finset.sum_sub_distrib]
  by_cases hnext : i.val + 1 < r + 2 <;> by_cases hprev : 0 < i.val <;>
    simp only [dite_eq_left, hnext, hprev, ite_true, ite_false,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero]
  all_goals
    simp only [rowWeight, hfirst]
    cases odd <;> simp only [pronkoChainLength, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and, ite_false, ite_true] at *
    all_goals
      split_ifs at * <;> first | omega | norm_num

private theorem sumWeights (r : ℕ) (odd : Bool) :
    ∑ j : Fin (r + 2), rowWeight odd j = (pronkoChainLength r odd : ℂ) / 2 := by
  classical
  cases odd
  · simp [rowWeight, pronkoChainLength, Nat.cast_add, Nat.cast_mul]
  · have hlast (j : Fin (r + 2)) : j.val + 1 = r + 2 ↔ j = Fin.last (r + 1) := by
      rw [Fin.ext_iff]
      change j.val + 1 = r + 2 ↔ j.val = r + 1
      omega
    simp only [rowWeight, true_and, hlast, Fin.sum_univ_castSucc,
      Fin.castSucc_ne_last, ite_false, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp [pronkoChainLength, Nat.cast_sub (show 1 ≤ 2 * (r + 2) by omega),
      Nat.cast_mul, Nat.cast_add]
    ring

private theorem commutator_sub_sum {N m : ℕ}
    (S E : PronkoSpinOperator N) (α : Fin m → ℂ)
    (h : Fin m → PronkoSpinOperator N) :
    pronkoCommutator (S - ∑ i, α i • h i) E =
      pronkoCommutator S E - ∑ i, α i • pronkoCommutator (h i) E := by
  simp only [pronkoCommutator, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, Finset.sum_sub_distrib]
  abel

theorem wishpool_solution : wishpool_target_prop := by
  intro r odd
  dsimp only
  intro lengthOK e h α hnonzero grade cartan central
  have columns (j : Fin (r + 2)) : ∑ i, α i * pronkoCartan odd i j = 1 := by
    have hz := central j
    rw [commutator_sub_sum, grade, sub_eq_zero] at hz
    simp only [cartan, ← mul_smul, ← Finset.sum_smul] at hz
    classical
    have hex : ∃ x y, e j x y ≠ 0 := by
      by_contra! hall
      apply hnonzero j
      ext x y
      exact hall x y
    obtain ⟨x, y, hxy⟩ := hex
    have hentry := congrArg (fun M : PronkoSpinOperator _ => M x y) hz
    simp only [Matrix.smul_apply, smul_eq_mul] at hentry
    apply mul_right_cancel₀ hxy
    simpa only [one_mul] using hentry.symm
  calc
    α 0 = ∑ i : Fin (r + 2), α i * (if i = 0 then 1 else 0) := by
      simp
    _ = ∑ i : Fin (r + 2), ∑ j : Fin (r + 2),
          (α i * pronkoCartan odd i j) * rowWeight odd j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← weightedRow lengthOK i, Finset.mul_sum]
      simp only [mul_assoc]
    _ = ∑ j : Fin (r + 2), rowWeight odd j := by
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, columns]
    _ = (pronkoChainLength r odd : ℂ) / 2 := sumWeights r odd
