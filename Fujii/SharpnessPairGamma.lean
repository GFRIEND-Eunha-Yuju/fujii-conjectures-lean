import Fujii.FifthOrderTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Enclosure of the scaled Euler integral by a finite rational function on the strip. -/
noncomputable section
open Complex Real Set Finset MeasureTheory intervalIntegral
open scoped Interval
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Fujii.SharpnessFine.PairBounds

/-- Removing `64 ^ z` makes the finite part of the Euler integral rational in `z`. -/
def scaledGamma (z : ℂ) := (1 / 64 : ℂ) ^ z * Complex.Gamma z

def gammaPolynomial (z : ℂ) : ℂ :=
  ∑ k ∈ range 257, (-64 : ℂ)^k / k.factorial / (z + k)

private def integrand (z : ℂ) (x : ℝ) := (x : ℂ) ^ (z-1) * (Real.exp (-(64*x)) : ℂ)
private def integrandPoly (z : ℂ) (x : ℝ) := (x : ℂ) ^ (z-1) * (FifthOrder.taylor 256 (64*x) : ℂ)

private lemma head_integrable {z : ℂ} (hz : 0 < z.re) :
    IntervalIntegrable (integrand z) volume 0 1 ∧ IntervalIntegrable (integrandPoly z) volume 0 1 := by
  have h := intervalIntegrable_cpow' (a := (0:ℝ)) (b := 1) (r := z-1) (by simpa using hz)
  refine ⟨h.mul_continuousOn (by fun_prop), ?_⟩
  apply h.mul_continuousOn
  have hc (n : ℕ) : Continuous (fun x : ℝ ↦ FifthOrder.taylor n (64*x)) := by
    unfold FifthOrder.taylor; fun_prop
  exact (Complex.continuous_ofReal.comp (hc 256)).continuousOn

private lemma head_poly {z : ℂ} (hz : 0 < z.re) : ∫ x in (0:ℝ)..1, integrandPoly z x = gammaPolynomial z := by
  let f (k : ℕ) (x : ℝ) := ((-64:ℂ)^k / k.factorial) * (x:ℂ) ^ (z - 1 + k)
  have hi (k : ℕ) : -1 < (z-1+k).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
  have he (x : ℝ) (hx : x ∈ Ι (0:ℝ) 1) : integrandPoly z x = ∑ k ∈ range 257, f k x := by
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
    simp only [integrandPoly, FifthOrder.taylor, ofReal_sum, ofReal_div, ofReal_pow, ofReal_neg,
      ofReal_mul, ofReal_ofNat, ofReal_natCast, mul_sum]
    apply sum_congr rfl; intro k _
    simp only [f, Complex.cpow_add _ _ hx0, cpow_natCast, ← neg_mul, mul_pow]; ring
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall he), intervalIntegral.integral_finsetSum]
  · unfold gammaPolynomial; apply sum_congr rfl; intro k _
    have hn : z + k ≠ 0 := Complex.ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α:=ℝ) k])
    dsimp only [f]
    rw [ intervalIntegral.integral_const_mul, integral_cpow (Or.inl (hi k))]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_cpow, Complex.zero_cpow hn, sub_zero, show z-1+(k:ℂ)+1 = z+k by ring]; ring
  · intro k _; exact (intervalIntegrable_cpow' (hi k)).const_mul _

private lemma tail_majorant {z : ℂ} (hu : z.re ≤ 1) {x : ℝ} (hx : 1 < x) :
    ‖integrand z x‖ ≤ Real.exp ((-64)*x) := by
  rw [integrand, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith) _, norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  apply Real.rpow_le_one_of_one_le_of_nonpos hx.le
  simpa using sub_nonpos.mpr hu

/-- An absolute disk of radius `10⁻²¹` valid also where the Gamma value is tiny. -/
theorem scaledGamma_sub_poly_le {z : ℂ} (hz : 0 < z.re) (hu : z.re ≤ 1) :
    ‖scaledGamma z - gammaPolynomial z‖ ≤ 1 / 10^21 := by
  have hh := head_integrable hz
  have hmajor := integrableOn_exp_mul_Ioi (by norm_num : (-64:ℝ)<0) 1
  have ht : IntegrableOn (integrand z) (Ioi 1) := hmajor.mono' (by unfold integrand; fun_prop)
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono (fun x hx ↦ tail_majorant hu hx))
  have hsplit := intervalIntegral.integral_interval_add_Ioi' hh.1 ht
  have hval : (∫ x in Ioi (0:ℝ), integrand z x) = scaledGamma z := by
    simpa only [integrand, scaledGamma, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using Complex.integral_cpow_mul_exp_neg_mul_Ioi hz (by norm_num : (0:ℝ)<64)
  have tail : ‖∫ x in Ioi (1:ℝ), integrand z x‖ ≤ Real.exp (-64) / 64 := by
    apply (MeasureTheory.norm_integral_le_integral_norm _).trans
    have h := integral_mono_ae ht.norm hmajor ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono
      (fun x hx ↦ tail_majorant hu hx))
    rw [integral_exp_mul_Ioi (by norm_num : (-64:ℝ)<0) 1] at h
    simpa only [mul_one, neg_div_neg_eq] using h
  have head : ‖(∫ x in (0:ℝ)..1, integrand z x) - gammaPolynomial z‖ ≤ 64^257 / ((257:ℕ).factorial : ℝ) := by
    rw [← head_poly hz, ← intervalIntegral.integral_sub hh.1 hh.2]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 64^257 / ((257:ℕ).factorial : ℝ)) ?_).trans (by norm_num)
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have he := FifthOrder.exp_le_taylor_even 128 (z:=64*x) (mul_nonneg (by norm_num) hx.1.le)
    have ho := FifthOrder.taylor_odd_le_exp 128 (z:=64*x) (mul_nonneg (by norm_num) hx.1.le)
    change Real.exp _ ≤ FifthOrder.taylor 256 _ at he
    change FifthOrder.taylor 257 _ ≤ Real.exp _ at ho
    rw [show FifthOrder.taylor 257 (64*x) = FifthOrder.taylor 256 (64*x) + (-(64*x))^257 / ((257:ℕ).factorial : ℝ) by
      unfold FifthOrder.taylor; rw [sum_range_succ] ] at ho
    have hp : |Real.exp (-(64*x)) - FifthOrder.taylor 256 (64*x)| ≤ (64*x)^257 / ((257:ℕ).factorial : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr he)]; rw [(show Odd 257 by decide).neg_pow, neg_div] at ho; linarith
    simp only [integrand, integrandPoly, ← mul_sub, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.sub_re, Complex.one_re]
    apply (mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hx.1.le _)).trans
    rw [mul_pow, ← mul_div_assoc, show x^(z.re-1) * (64^257*x^257) = 64^257 * x^(z.re-1+(257:ℝ)) by
      rw [Real.rpow_add hx.1, show x^(257:ℝ) = x^(257:ℕ) from Real.rpow_natCast x 257]; ring]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg (by norm_num : (0:ℝ) ≤ 64) _)
      (Real.rpow_le_one hx.1.le hx.2 (by linarith))) (Nat.cast_nonneg _)
  have hnorm : ‖scaledGamma z - gammaPolynomial z‖ ≤ 64^257 / ((257:ℕ).factorial : ℝ) + Real.exp (-64) / 64 := by
    rw [← hval, ← hsplit, add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add head tail)
  apply hnorm.trans
  have he : Real.exp (-64) ≤ (1/2:ℝ)^64 := by
    rw [show (-64:ℝ) = (64:ℕ) * (-1:ℝ) by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
  have hf : 64^257 / ((257:ℕ).factorial : ℝ) ≤ 1/10^23 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast (show 64^257*10^23 ≤ 1*(257:ℕ).factorial by decide +kernel)
  exact (add_le_add hf (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 64))).trans (by norm_num1)

end Fujii.SharpnessFine.PairBounds
