import Fujii.LargeOrder

/-! Section 2, the seven Euler factors at sharpness ten. The Gamma recurrence keeps
any finite initial segment of Euler's product. Its remaining factor is bounded by
Euler's integral on the translated positive line. -/
noncomputable section
open Complex Finset
namespace Fujii

/-- A finite Euler comparison for the squared modulus, at every ordinate. -/
theorem gamma_ratio_sq_mul_euler_factors_le_one {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    (‖Complex.Gamma z‖ / Real.Gamma z.re)^2 *
      ∏ j ∈ range n, (1 + (z.im / (z.re + j))^2) ≤ 1 := by
  have hpos (k : ℕ) : 0 < (z + k).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod (k : ℕ) : (‖Complex.Gamma z‖ / Real.Gamma z.re)^2 *
      ∏ j ∈ range k, (1 + (z.im / (z.re + j))^2) =
      (‖Complex.Gamma (z+k)‖ / Real.Gamma (z.re+k))^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < z.re + k := by simpa using hpos k
      have hn : z + k ≠ 0 := fun h => by simpa [h] using hpos k
      have hs := Complex.sq_norm_sub_sq_re (z+k)
      simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero] at hs
      have he : 1 + (z.im / (z.re + k))^2 = (‖z+k‖ / (z.re+k))^2 := by
        field_simp
        linarith only [hs]
      rw [prod_range_succ, ← mul_assoc, ih, he, Nat.cast_succ, Nat.cast_succ,
        ← add_assoc, ← add_assoc, Complex.Gamma_add_one _ hn, Real.Gamma_add_one hp.ne', norm_mul,
        mul_div_mul_comm, mul_pow, mul_comm]
  rw [hprod]
  have hp := Real.Gamma_pos_of_pos (hpos n)
  have hRatio : ‖Complex.Gamma (z+n)‖ / Real.Gamma (z.re+n) ≤ 1 :=
    (div_le_one (by simpa using hp)).mpr (by simpa using norm_Gamma_le_real (hpos n))
  have hnn : 0 ≤ ‖Complex.Gamma (z+n)‖ / Real.Gamma (z.re+n) :=
    div_nonneg (norm_nonneg _) (by simpa using hp.le)
  simpa using pow_le_pow_left₀ hnn hRatio 2

/-- The two published lower coefficients, treated as exact decimal rationals. -/
theorem six_euler_factors_ten_lower {x : ℝ} (hx : 0 ≤ x) :
    1 + 0.01379*x + 0.00005037*x^2 ≤
      ∏ j ∈ range 6, (1 + x / (10*((j : ℝ)+1) + 1/2)^2) := by
  norm_num [Finset.prod_range_succ]
  apply sub_nonneg.mp
  ring_nf
  positivity

/-- Completing the square proves the strict comparison for every real `x`. -/
theorem six_euler_quadratic_ten_gt (x : ℝ) :
    (x+1/4)/36 < 1 + 0.01379*x + 0.00005037*x^2 := by
  nlinarith only [sq_nonneg (x - 6294500 / 45333)]

/-- The Gamma bound at sharpness ten holds for all real ordinates, including zero. -/
theorem gammaRatio_ten_le (t : ℝ) : gammaRatio 10 (1/2) t ≤ 3 / (1/4 + t^2) := by
  let z := vertical (1/2) t / (10 : ℂ)
  have hre : z.re = (1/2 : ℝ)/10 := by norm_num [z, vertical, Complex.div_re]
  have him : z.im = t/10 := by norm_num [z, vertical, Complex.div_im]
  have he := gamma_ratio_sq_mul_euler_factors_le_one (z := z) (by rw [hre]; norm_num) 7
  have hf (k : ℕ) : (z.im / (z.re + k))^2 = t^2 / (10*(k:ℝ)+1/2)^2 := by
    rw [hre, him, div_pow]
    have hk : (0 : ℝ) ≤ k := by positivity
    field_simp <;> ring
  have hratio : ‖Complex.Gamma z‖ / Real.Gamma z.re = gammaRatio 10 (1/2) t := by
    simp only [hre, gammaRatio]; norm_num [z]
  simp_rw [hf] at he
  rw [hratio, show 7 = 6 + 1 by decide, prod_range_succ'] at he
  simp only [Nat.cast_add_one, Nat.cast_zero, mul_zero, zero_add] at he
  let D : ℝ := 1/4 + t^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hfirst : 1 + t^2 / (1/2:ℝ)^2 = 4 * D := by dsimp [D]; ring
  have hlow := (six_euler_quadratic_ten_gt (t^2)).le.trans (six_euler_factors_ten_lower (sq_nonneg t))
  rw [hfirst] at he
  have hfac : D/36 ≤ ∏ j ∈ range 6, (1 + t^2 / (10*((j:ℝ)+1)+1/2)^2) := by
    simpa only [D, add_comm (1/4 : ℝ)] using hlow
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfac (by positivity : 0 ≤ 4*D))
    (sq_nonneg (gammaRatio 10 (1/2) t))
  have hsq : (gammaRatio 10 (1/2) t * D)^2 ≤ 9 := by
    nlinarith only [hb.trans he]
  exact (le_div_iff₀ hD).mpr (by nlinarith only [hsq, sq_nonneg (gammaRatio 10 (1/2) t * D - 3)])

end Fujii
