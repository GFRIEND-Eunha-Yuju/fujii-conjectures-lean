import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Normalized differences, with spacing two, of the odd-power Dirichlet kernel. -/
noncomputable section
open Set
namespace Fujii.SharpnessBetaEuler

/-- Apply `f ↦ (f(x) - f(x+2))/2` exactly `j` times to `x ↦ x^(-q)`. -/
def powerDiff : ℕ → ℂ → ℝ → ℂ
  | 0, q, x => (x : ℂ) ^ (-q)
  | j+1, q, x => (powerDiff j q x - powerDiff j q (x+2)) / 2

/-- Each normalized difference satisfies the same derivative identity as the power kernel. -/
theorem hasDerivAt_powerDiff (j : ℕ) {q : ℂ} (hq : 0 < q.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (powerDiff j q) (-q * powerDiff j (q+1) x) x := by
  induction j generalizing x with
  | zero =>
    have hn : q ≠ 0 := fun h ↦ by simp [h] at hq
    simpa only [powerDiff, show -q-1 = -(q+1) by ring] using
      hasDerivAt_ofReal_cpow_const hx.ne' (neg_ne_zero.mpr hn)
  | succ j ih =>
    have hd := ((ih hx).sub ((ih (by linarith : 0 < x+2)).comp_add_const x 2)).div_const 2
    convert hd using 1
    · rfl
    · simp only [powerDiff]; ring

/-- A difference of order `j` gains `x⁻ʲ`, including at arbitrarily large imaginary height. -/
theorem norm_powerDiff_le (j : ℕ) {q : ℂ} (hq : 0 < q.re) {B x : ℝ}
    (hB : ‖q‖ + j ≤ B) (hx : 0 < x) :
    ‖powerDiff j q x‖ ≤ B ^ j * x ^ (-q.re - j) := by
  induction j generalizing q x with
  | zero => simp [powerDiff, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  | succ j ih =>
    have hB₀ : 0 ≤ B := by exact le_trans (by positivity) hB
    have hq' : 0 < (q+1).re := by simp; linarith
    have hqB : ‖q‖ ≤ B := (le_add_of_nonneg_right (by positivity)).trans hB
    have hb' : ‖q+1‖ + (j:ℝ) ≤ B := by
      have h := norm_add_le q 1
      rw [norm_one] at h
      rw [Nat.cast_succ] at hB
      linarith
    let C := ‖q‖ * (B ^ j * x ^ (-(q+1).re - j))
    have hd (t : ℝ) (ht : t ∈ Icc x (x+2)) :
        ‖-q * powerDiff j (q+1) t‖ ≤ C := by
      rw [norm_mul, norm_neg]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine (ih hq' hb' (hx.trans_le ht.1)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hB₀ _)
      have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
      exact Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)
    have h := (convex_Icc x (x+2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t (ht : t ∈ Icc x (x+2)) ↦ (hasDerivAt_powerDiff j hq (hx.trans_le ht.1)).hasDerivWithinAt) hd
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
    rw [show x + 2 - x = 2 by ring] at h
    norm_num only [Real.norm_ofNat] at h
    rw [powerDiff, norm_div, norm_sub_rev]
    norm_num only [Complex.norm_ofNat]
    refine (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (h.trans ?_)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    dsimp only [C]
    simp only [Complex.add_re, Complex.one_re, Nat.cast_succ, pow_succ]
    rw [show -(q.re+1) - j = -q.re-((j:ℝ)+1) by ring]
    calc
      _ ≤ B * (B ^ j * x ^ (-q.re - ((j:ℝ)+1))) :=
        mul_le_mul_of_nonneg_right hqB (mul_nonneg (pow_nonneg hB₀ _) (Real.rpow_nonneg hx.le _))
      _ = _ := by ring

end Fujii.SharpnessBetaEuler
