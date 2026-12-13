import Fujii.SharpnessHardySignsEval
import Fujii.SharpnessBetaEulerEnclosure

/-! Identification of the integer Pascal weights with the analytic Euler coefficients. -/
open Finset Fujii.SharpnessBetaEuler
namespace Fujii.SharpnessHardySigns

theorem pascal_choose (j k : ℕ) : (pascal j k).1 = j.choose k := by
  induction k with
  | zero => simp [pascal]
  | succ k ih =>
    simp only [pascal, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private theorem tailNumerator_zero_add (j : ℕ) : tailNumerator j 0 + 1 = 2^j := by
  rw [← Nat.sum_range_choose, tailNumerator]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp

theorem pascal_tail (j k : ℕ) (hk : k ≤ j) : (pascal j k).2 + tailNumerator j k = 2^j := by
  induction k with
  | zero => simpa [pascal, Nat.add_comm] using tailNumerator_zero_add j
  | succ k ih =>
    have h := ih (by omega)
    have hs := tailNumerator_step (J:=j) (k:=k) (by omega)
    simp only [pascal, pascal_choose, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
    omega

theorem weightAt_prefix (c : Params) {n : ℕ} (hn : n < c.m) : weightAt c n = 2^c.j := by
  simp [weightAt, hn]

theorem weightAt_tail (c : Params) {k : ℕ} (hk : k ≤ c.j) :
    weightAt c (c.m + k) = (tailNumerator c.j k : ℤ) := by
  simp only [weightAt, Nat.not_lt.mpr (Nat.le_add_right ..), if_false, Nat.add_sub_cancel_left]
  have h := congrArg (Nat.cast : ℕ → ℤ) (pascal_tail c.j k hk)
  push_cast at h
  omega

/-- Indexed checks on a concatenation use the length of the first block as offset. -/
theorem allFrom_append (ok : ℕ → Node → Bool) (a b : List Node) (n : ℕ) :
    allFrom ok n (a ++ b) = (allFrom ok n a && allFrom ok (n+a.length) b) := by
  induction a generalizing n with
  | nil => simp [allFrom]
  | cons v vs ih => simp [allFrom, ih, Bool.and_assoc, Nat.add_assoc, Nat.add_comm 1]

theorem allFrom_get (c : Params) {rows : List Node} {n : ℕ}
    (h : allFrom (nodeCheck c) n rows = true) (k : ℕ) (hk : k < rows.length) :
    nodeCheck c (n+k) (rows.getD k default) = true := by
  induction rows generalizing n k with
  | nil => simp at hk
  | cons v vs ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      have hlt : k < vs.length := by simpa using hk
      simpa [List.getD, Nat.add_assoc, Nat.add_comm 1] using ih h.2 k hlt

end Fujii.SharpnessHardySigns
