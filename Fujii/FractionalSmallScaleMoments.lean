import Fujii.LevyMultiplier
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Real.Pi.Bounds

/-! Bounds for the centered log-Gamma exponent on the positive Mellin line.
The real part gives an integrable envelope after scaling the frequency by `√c`.
The imaginary part is controlled by the third moment of the jump density. -/
noncomputable section
open Set MeasureTheory
namespace Fujii.SmallScaleSaddle

/-- The log of the normalized order-one symbol with the digamma drift removed. -/
def centered (c t : ℝ) : ℂ := ∫ v in Ioi (0 : ℝ), levyIntegrand 1 c t v

private lemma coordinates (c t v : ℝ) :
    (levyIntegrand 1 c t v).re = (Real.cos (t*v) - 1) * levyDensity 1 c v ∧
    (levyIntegrand 1 c t v).im = (t*v - Real.sin (t*v)) * levyDensity 1 c v := by
  have h : -((t:ℂ)*Complex.I)*(v:ℂ) = ((-(t*v):ℝ):ℂ)*Complex.I := by push_cast; ring
  simp [levyIntegrand, levyPhase, h, Complex.exp_re, Complex.exp_im, sub_eq_add_neg, add_comm]

/-- The absolute value of the real part on the natural frequency scale. -/
theorem centered_re_lower {s : ℝ} (hs : 1 ≤ s) (u : ℝ) :
    -(6 * u^2) ≤ (centered (s^2) (s*u)).re := by
  have hs' : 0 < s := by linarith
  have hc : 0 < s^2 := by positivity
  have h := integral_norm_const_mul_levyIntegrand_le one_pos hc (s*u) (1:ℂ)
  simp only [one_mul, norm_one, div_one] at h
  have hn : ‖centered (s^2) (s*u)‖ ≤ (s*u)^2 * (2/s^2 + 1) * (2/s^2) :=
    (norm_integral_le_integral_norm _).trans h
  have hdiv : 2/s^2 ≤ 2 := (div_le_iff₀ hc).mpr (by nlinarith [sq_nonneg (s-1)])
  have he : (s*u)^2 * (2/s^2 + 1) * (2/s^2) = 2*u^2*(2/s^2+1) := by field_simp
  rw [he] at hn
  linarith [Complex.abs_re_le_norm (centered (s^2) (s*u)), neg_abs_le (centered (s^2) (s*u)).re,
    mul_le_mul_of_nonneg_left (show 2/s^2+1 ≤ 3 by linarith) (show 0 ≤ 2*u^2 by positivity)]

private lemma moment_bound {c v : ℝ} (hv : 0 < v) :
    v^3 * levyDensity 1 c v ≤ (v + v^2)*Real.exp (-c*v) := by
  have hgap : 0 < 1 - Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (Real.exp_pos (-v)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  have hg : v ≤ (v+1)*(1-Real.exp (-v)) := by nlinarith only [h]
  rw [levyDensity, neg_one_mul, mul_div_assoc', div_le_iff₀ (mul_pos hv hgap)]
  convert mul_le_mul_of_nonneg_right hg (show 0 ≤ v^2 * Real.exp (-c*v) by positivity) using 1 <;> ring

private lemma integrated_third_bound {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |(centered c t).im| ≤ |t|^3 / 6 * (1/c^2 + 2/c^3) := by
  let m₁ := fun v : ℝ => v * Real.exp (-c*v)
  let m₂ := fun v : ℝ => v^2 * Real.exp (-c*v)
  have h₁ : IntegrableOn m₁ (Ioi 0) := by
    simpa [m₁] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) one_pos hc
  have h₂ : IntegrableOn m₂ (Ioi 0) := by
    simpa [m₂] using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (by norm_num) one_pos hc
  have val₁ : (∫ v in Ioi (0:ℝ), m₁ v) = 1/c^2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) one_pos (by norm_num) hc
    norm_num [m₁, Real.rpow_neg hc.le, Real.Gamma_nat_eq_factorial, one_div] at h ⊢
    exact h
  have val₂ : (∫ v in Ioi (0:ℝ), m₂ v) = 2/c^3 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 2) one_pos (by norm_num) hc
    norm_num [m₂, Real.rpow_neg hc.le, Real.Gamma_nat_eq_factorial, div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hi := integrableOn_levyIntegrand one_pos hc t
  change |Complex.im (∫ v in Ioi (0:ℝ), levyIntegrand 1 c t v)| ≤ _
  rw [← (show (∫ v in Ioi (0:ℝ), (levyIntegrand 1 c t v).im) = (∫ v in Ioi (0:ℝ), levyIntegrand 1 c t v).im from integral_im hi)]
  calc
    _ ≤ ∫ v in Ioi (0:ℝ), ‖(levyIntegrand 1 c t v).im‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in Ioi (0:ℝ), |t|^3/6*(m₁ v + m₂ v) := by
      apply integral_mono_ae hi.im.norm ((h₁.add h₂).const_mul _)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      change |(levyIntegrand 1 c t v).im| ≤ |t|^3/6*(m₁ v+m₂ v)
      rw [(coordinates c t v).2, abs_mul, abs_of_pos (levyDensity_pos one_pos hv c)]
      calc
        _ ≤ |t*v|^3/6 * levyDensity 1 c v := mul_le_mul_of_nonneg_right (Real.abs_sub_sin_le _) (levyDensity_pos one_pos hv c).le
        _ = |t|^3/6 * (v^3*levyDensity 1 c v) := by rw [abs_mul t v, abs_of_pos (show 0 < v from hv)]; ring
        _ ≤ _ := by simpa [m₁, m₂, add_mul] using mul_le_mul_of_nonneg_left (moment_bound (c := c) hv) (show 0 ≤ |t|^3/6 by positivity)
    _ = _ := by rw [integral_const_mul, integral_add h₁ h₂, val₁, val₂]

/-- The phase error vanishes uniformly on every bounded set of scaled frequencies. -/
theorem centered_im_bound {s : ℝ} (hs : 1 ≤ s) (u : ℝ) :
    |(centered (s^2) (s*u)).im| ≤ |u|^3 / s := by
  have hs' : 0 < s := by linarith
  have h := integrated_third_bound (sq_pos_of_pos hs') (s*u)
  rw [abs_mul, abs_of_pos hs'] at h
  refine h.trans ?_
  calc _ = (|u|^3 / s) * ((1+2/s^2)/6) := by field_simp
       _ ≤ (|u|^3 / s) * 1 := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         have : 2/s^2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hs')).mpr (by nlinarith [sq_nonneg (s-1)])
         linarith
       _ = _ := mul_one _

/-- A positive decay constant from the small-jump part of the Lévy exponent. -/
def decayConstant : ℝ := (2 / Real.pi^2) * Real.exp (-1)

theorem decayConstant_pos : 0 < decayConstant := by unfold decayConstant; positivity

/-- The estimate holds on every positive line, at all frequencies. -/
theorem centered_re_upper {c : ℝ} (hc : 0 < c) (t : ℝ) :
    (centered c t).re ≤ -(decayConstant * t^2 / (c+|t|)) := by
  let b := 1/(c+|t|)
  let f := fun v : ℝ => -(levyIntegrand 1 c t v).re
  have hb : 0 < b := by dsimp [b]; positivity
  have hcb : (c+|t|)*b = 1 := by dsimp [b]; field_simp
  have hI := integrableOn_levyIntegrand one_pos hc t
  have hf : IntegrableOn f (Ioi 0) := hI.re.neg
  have hn (v : ℝ) (hv : 0 < v) : 0 ≤ f v := by
    dsimp [f]; rw [(coordinates c t v).1]; exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.cos_le_one _)) (levyDensity_pos one_pos hv c).le)
  have hfront (v : ℝ) (hv : v ∈ Ioc 0 b) : decayConstant*t^2 ≤ f v := by
    have htotal : (c+|t|)*v ≤ 1 := hcb ▸ mul_le_mul_of_nonneg_left hv.2 (add_pos_of_pos_of_nonneg hc (abs_nonneg t)).le
    have hcv : c*v ≤ 1 := by nlinarith only [htotal, mul_nonneg (abs_nonneg t) hv.1.le]
    have htv : |t*v| ≤ 1 := by rw [abs_mul, abs_of_pos hv.1]; nlinarith only [htotal, mul_nonneg hc.le hv.1.le]
    have hcos := Real.cos_le_one_sub_mul_cos_sq (htv.trans (by linarith [Real.pi_gt_three]))
    have hg : 0 < 1 - Real.exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hv.1]))
    have heg : 1 - Real.exp (-v) ≤ v := by linarith [Real.add_one_le_exp (-v)]
    have hden : Real.exp (-1) ≤ v^2 * levyDensity 1 c v := by
      rw [levyDensity, neg_one_mul, mul_div_assoc', le_div_iff₀ (mul_pos hv.1 hg)]
      have he : Real.exp (-1) ≤ Real.exp (-c*v) := Real.exp_le_exp.mpr (by linarith)
      calc _ ≤ Real.exp (-1)*(v*v) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heg hv.1.le) (Real.exp_pos _).le
           _ ≤ _ := by simpa [sq, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left he (sq_nonneg v)
    dsimp [f]; rw [(coordinates c t v).1]
    calc
      decayConstant*t^2 ≤ (2/Real.pi^2*t^2)*(v^2*levyDensity 1 c v) := by
        simpa only [decayConstant, mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_left hden (show 0 ≤ 2/Real.pi^2*t^2 by positivity)
      _ = (2/Real.pi^2*(t*v)^2)*levyDensity 1 c v := by ring
      _ ≤ _ := by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hcos]) (levyDensity_pos one_pos hv.1 c).le
  have hlow : b*(decayConstant*t^2) ≤ ∫ v in Ioi 0, f v := by
    calc
      _ = ∫ _ in Ioc 0 b, decayConstant*t^2 := by rw [setIntegral_const, Real.volume_real_Ioc_of_le hb.le, sub_zero, smul_eq_mul]
      _ ≤ ∫ v in Ioc 0 b, f v := setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc])) (hf.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hfront
      _ ≤ _ := setIntegral_mono_set hf (by filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv using hn v hv) (.of_forall fun _ hx => Ioc_subset_Ioi_self hx)
  have heq : (∫ v in Ioi 0, f v) = -(centered c t).re := by
    dsimp [f, centered]; rw [integral_neg]; congr 1; exact integral_re hI
  rw [heq] at hlow
  have hh : decayConstant*t^2/(c+|t|) ≤ -(centered c t).re := by
    calc _ = b*(decayConstant*t^2) := by dsimp [b]; ring
         _ ≤ _ := hlow
  linarith only [hh]

end Fujii.SmallScaleSaddle
