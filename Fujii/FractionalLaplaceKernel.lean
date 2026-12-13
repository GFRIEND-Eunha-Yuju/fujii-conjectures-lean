import Fujii.IntegerIdentification
import Fujii.KernelReality

/-! Rescaling Mellin inversion and the one-step exponential convolution in §3. -/
noncomputable section
open Complex MeasureTheory Set
namespace Fujii

private lemma inverseIntegrand_scaled {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (q u : ℝ) :
    inverseIntegrand a q x (vertical a (a*u)) =
      (a ^ (-q) : ℝ) • inverseIntegrand 1 q (x ^ a) (vertical 1 u) := by
  have hs : vertical a (a*u) = (a:ℂ) * vertical 1 u := by simp [vertical]; ring
  have hpow : (x : ℂ) ^ (-((a:ℂ) * vertical 1 u)) = ((x ^ a : ℝ) : ℂ) ^ (-vertical 1 u) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx a).ne'),
      ← Complex.ofReal_log hx.le, ← Complex.ofReal_log (Real.rpow_nonneg hx.le _),
      Real.log_rpow hx, Complex.ofReal_mul]; congr 1; ring
  rw [hs, inverseIntegrand, hpow, inverseIntegrand, Complex.real_smul, mellinSymbol, mellinSymbol,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
  simp only [Real.log_one, Complex.ofReal_one, ofReal_zero, sub_zero, div_one]
  rw [Real.rpow_def_of_pos ha, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
    mul_sub, Complex.exp_sub, mul_neg, mul_comm ((Real.log a : ℝ) : ℂ) (q:ℂ), Complex.exp_neg]
  ring

/-- On the positive axis the sharpness parameter rescales the argument and the mass. -/
theorem inverseKernel_eq_one_rpow {a q x : ℝ} (ha : 0 < a) (hq : 0 < q) (hx : 0 < x) :
    inverseKernel a q x = (a ^ (1-q)) • inverseKernel 1 q (x ^ a) := by
  let F := fun u : ℝ => inverseIntegrand a q x (vertical a u)
  let G := fun u : ℝ => inverseIntegrand 1 q (x ^ a) (vertical 1 u)
  have hsub : (∫ u, F u) = a • ∫ u, F (a*u) := by
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr ha), smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hF (u : ℝ) : F (a*u) = (a^(-q)) • G u := inverseIntegrand_scaled ha hx q u
  rw [inverseKernel_eq_line ha hq hx ha]
  change (1 / (2 * Real.pi) : ℝ) • (∫ u, F u) =
    (a ^ (1-q)) • ((1 / (2 * Real.pi) : ℝ) • ∫ u, G u)
  rw [hsub]; simp_rw [hF]; rw [integral_smul, sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]
  simp only [smul_smul]; congr 1; ring

private lemma div_power_scaled {a y t : ℝ} (ha : 0 < a) (hy : 0 < y) (ht : 0 < t) :
    (y / t ^ (1/a)) ^ a = y ^ a / t := by
  rw [Real.div_rpow hy.le (Real.rpow_nonneg ht.le _), ← Real.rpow_mul ht.le,
    div_mul_cancel₀ _ ha.ne', Real.rpow_one]

/-- The exponential step at arbitrary sharpness, in the variable used by the corollary. -/
theorem inverseKernel_rescaled_add_one {a q y z : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hy : 0 < y) (hz : 0 < z) :
    inverseKernel a (q+1) (y / z ^ (-1/a)) =
      (1/a : ℝ) • ∫ t in Ioi (0:ℝ), (Real.exp (-(z*t)) / t) • inverseKernel a q (y / t ^ (1/a)) := by
  let x := y / z ^ (-1/a)
  have hx : 0 < x := div_pos hy (Real.rpow_pos_of_pos hz _)
  have hxa : x ^ a = y ^ a * z := by
    dsimp only [x]; rw [Real.div_rpow hy.le (Real.rpow_nonneg hz.le _), ← Real.rpow_mul hz.le,
      div_mul_cancel₀ _ ha.ne', Real.rpow_neg_one, div_inv_eq_mul]
  let f := fun v : ℝ => (Real.exp (-v) / v) • inverseKernel 1 q (x^a/v)
  have hstep : inverseKernel 1 (q+1) (x^a) = ∫ v in Ioi (0:ℝ), f v := by
    simpa only [f, Complex.real_smul, Complex.ofReal_div] using
      inverseKernel_one_add_one hq (Real.rpow_pos_of_pos hx a)
  have hscale : (a ^ (1-(q+1)) : ℝ) = 1/a * a ^ (1-q) := by
    rw [show 1-(q+1) = (1-q)-1 by ring, Real.rpow_sub_one ha.ne']; ring
  have hchange : (∫ v in Ioi (0:ℝ), f v) = z • ∫ t in Ioi (0:ℝ), f (z*t) := by
    simpa only [mul_zero] using (integral_comp_mul_left_Ioi' f 0 hz).symm
  rw [inverseKernel_eq_one_rpow ha (by linarith) hx, hstep, hchange, ← integral_smul, ← integral_smul,
    ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have he : x^a/(z*t) = (y/t^(1/a))^a := by
    rw [hxa, div_power_scaled ha hy ht]; field_simp
  dsimp only [f]; rw [he, inverseKernel_eq_one_rpow ha hq (div_pos hy (Real.rpow_pos_of_pos ht _))]
  simp only [smul_smul, hscale]; congr 1; field_simp

/-- Real form of the one-step identity, with exactly the paper's normalization. -/
theorem inverseKernel_re_rescaled_add_one {a q y z : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hy : 0 < y) (hz : 0 < z) :
    (inverseKernel a (q+1) (y / z ^ (-1/a))).re =
      1/a * ∫ t in Ioi (0:ℝ), (Real.exp (-(z*t)) / t) * (inverseKernel a q (y / t ^ (1/a))).re := by
  have he := inverseKernel_rescaled_add_one ha hq hy hz
  apply Complex.ofReal_injective
  rw [ofReal_re_inverseKernel ha (by linarith) (div_pos hy (Real.rpow_pos_of_pos hz _)), he,
    Complex.real_smul, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1; apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [Complex.real_smul, Complex.ofReal_mul,
    ofReal_re_inverseKernel ha hq (div_pos hy (Real.rpow_pos_of_pos ht _))]

end Fujii
