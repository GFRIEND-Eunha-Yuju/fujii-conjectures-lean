import Fujii.LargeOrder
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Real.Pi.Bounds

/-! The exact critical-line Gamma modulus and a real exponential envelope at order `1/5`. -/
noncomputable section
open Complex Real
namespace Fujii

/-- Euler reflection at `1/2 + it`, with the real-axis normalization divided out. -/
theorem gammaRatio_one_half_sq (t : ℝ) : (gammaRatio 1 (1/2) t)^2 = (Real.cosh (π*t))⁻¹ := by
  let z := vertical (1/2) t
  have href : 1-z = (starRingEnd ℂ) z := by
    apply Complex.ext <;> norm_num [z, vertical, Complex.mul_re, Complex.mul_im]
  have hsin : Complex.sin ((π:ℂ)*z) = (Real.cosh (π*t) : ℂ) := by
    have hx : (π:ℂ)*z = (π:ℂ)/2 + ((π*t : ℝ) : ℂ)*I := by
      simp only [z, vertical, ofReal_div, ofReal_one, ofReal_ofNat, ofReal_mul]; ring
    rw [hx, Complex.sin_add_mul_I, Complex.sin_pi_div_two, Complex.cos_pi_div_two]
    simp
  have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub z)
  rw [href, Complex.Gamma_conj, hsin, norm_mul, Complex.norm_conj, norm_div,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, abs_of_pos (Real.cosh_pos _)] at h
  rw [gammaRatio, Complex.ofReal_one, div_one, div_one, div_pow, Real.Gamma_one_half_eq,
    Real.sq_sqrt Real.pi_pos.le, sq, h]
  field_simp [Real.pi_ne_zero, (Real.cosh_pos _).ne']

/-- The individual normalized spectral weight appearing in Theorem 3.3. -/
theorem gammaRatio_fifth_eq_cosh (t : ℝ) : (gammaRatio 1 (1/2) t) ^ (1/5 : ℝ) =
    (Real.cosh (π*t)) ^ (-(1/10 : ℝ)) := by
  have hp := (gammaRatio_pos (a := 1) (σ := 1/2) (by norm_num) (by norm_num) t).le
  rw [show (1/5 : ℝ) = (2:ℝ)*(1/10) by norm_num, Real.rpow_mul hp,
    Real.rpow_two, gammaRatio_one_half_sq, Real.inv_rpow (Real.cosh_pos _).le,
    Real.rpow_neg (Real.cosh_pos _).le]

/-- Rational envelope obtained from `cosh x ≥ exp |x| / 2`. -/
theorem cosh_fifth_le_exp (t : ℝ) : (Real.cosh (π*t)) ^ (-(1/10 : ℝ)) ≤
    1.072 / Real.exp (0.314 * |t|) := by
  let x := π*|t|
  have hx : Real.cosh (π*t) = Real.cosh x := by
    rcases le_total 0 t with h | h
    · simp [x, abs_of_nonneg h]
    · simp [x, abs_of_nonpos h]
  have he : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]; linarith only [Real.exp_pos (-x)]
  have ht : (2:ℝ)^(1/10:ℝ) ≤ 1.072 := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by norm_num : (0:ℝ) ≤ 1.072)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [hx]
  calc
    _ ≤ (Real.exp x / 2) ^ (-(1/10 : ℝ)) := Real.rpow_le_rpow_of_nonpos
      (by positivity) he (by norm_num)
    _ = (2:ℝ) ^ (1/10:ℝ) / Real.exp (x*(1/10)) := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow (Real.exp_pos _).le (by norm_num),
        Real.exp_mul x (1/10), inv_div]
    _ ≤ _ := div_le_div₀ (by positivity) ht (Real.exp_pos _) (Real.exp_le_exp.mpr (by
      dsimp only [x]; nlinarith only [mul_nonneg (sub_nonneg.mpr Real.pi_gt_d2.le) (abs_nonneg t)]))

end Fujii
