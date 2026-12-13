import Fujii.FifthOrderSeries
import Fujii.VerticalDecay

/-! The Laplace transform of the positive jump series on the inversion line. -/
noncomputable section
open Set MeasureTheory Complex Filter
namespace Fujii.FifthOrder

def damping (g u : ℝ) := Complex.exp (-(vertical 3 g) * u)
def damped (g : ℝ) (f : ℝ → ℝ) (u : ℝ) := damping g u * f u
def laplace (g : ℝ) (f : ℝ → ℝ) := ∫ u in Ioi (0:ℝ), damped g f u

lemma norm_damping (g u : ℝ) : ‖damping g u‖ = Real.exp (-3*u) := by simp [damping, Complex.norm_exp]

lemma damping_zero (u : ℝ) : damping 0 u = (Real.exp (-3*u) : ℝ) := by simp [damping, vertical, ofReal_exp]

lemma damping_split (g u v : ℝ) : damping g u = damping g v * damping g (u-v) := by
  rw [damping, damping, damping, ← Complex.exp_add, ofReal_sub]; congr 1; ring

lemma integrable_damped_jump (g : ℝ) : IntegrableOn (damped g jump) (Ioi 0) := by
  apply (int_decay_jump (by norm_num : (0:ℝ)<3)).mono'
  · exact ((by unfold damping; fun_prop : Measurable (damping g)).mul (Complex.measurable_ofReal.comp measurable_jump)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    simp [damped, norm_damping, abs_of_nonneg (jump_bounds hu).1.le]

private lemma damped_power_succ (n : ℕ) (g : ℝ) {u : ℝ} (hu : 0 < u) :
    damped g (jumpPower (n+1)) u = ∫ v in (0:ℝ)..u,
      (ContinuousLinearMap.mul ℝ ℂ) (damped g (jumpPower n) v) (damped g jump (u-v)) := by
  rw [damped, jumpPower, intervalIntegral.integral_of_le hu.le, integral_Ioc_eq_integral_Ioo]
  have hcast : (∫ v in Ioo (0:ℝ) u, ((jumpPower n v * jump (u-v) : ℝ) : ℂ)) =
      ((∫ v in Ioo (0:ℝ) u, jumpPower n v * jump (u-v) : ℝ) : ℂ) := integral_ofReal
  rw [← hcast, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo; intro v _
  change damping g u * ((jumpPower n v * jump (u-v) : ℝ) : ℂ) = (damping g v * jumpPower n v) * (damping g (u-v) * jump (u-v))
  rw [ofReal_mul, damping_split g u v]; ring

lemma laplace_power (g : ℝ) (n : ℕ) : IntegrableOn (damped g (jumpPower n)) (Ioi 0) ∧
    laplace g (jumpPower n) = (laplace g jump)^(n+1) := by
  induction n with
  | zero => exact ⟨integrable_damped_jump g, by simp [jumpPower]⟩
  | succ n ih =>
    have h := integrable_posConvolution ih.1 (integrable_damped_jump g) (ContinuousLinearMap.mul ℝ ℂ)
    refine ⟨h.integrableOn.congr_fun (fun u hu => ?_) measurableSet_Ioi, ?_⟩
    · rw [posConvolution, indicator_of_mem hu, damped_power_succ n g hu]
    · unfold laplace at *
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => damped_power_succ n g hu), integral_posConvolution ih.1 (integrable_damped_jump g), pow_succ]
      rw [← ih.2]; rfl

lemma integrable_damped_series (g : ℝ) : IntegrableOn (damped g jumpSeries) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (by norm_num : (-3+7/64:ℝ)<0) 0).const_mul (7/32:ℝ)).mono'
  · exact ((by unfold damping; fun_prop : Measurable (damping g)).mul (Complex.measurable_ofReal.comp measurable_jumpSeries)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have hb := jumpSeries_bounds hu
    rw [damped, norm_mul, norm_damping, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ((jump_bounds hu).1.le.trans hb.1)]
    calc _ ≤ Real.exp (-3*u) * ((7/32) * Real.exp ((7/64)*u)) := mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos _).le
         _ = _ := by rw [add_mul, Real.exp_add]; ring

/-- Exponentiating the single-jump transform produces all convolution powers, including the atom at zero. -/
theorem laplace_series (g : ℝ) : 1 + laplace g jumpSeries = Complex.exp (laplace g jump) := by
  let F (n : ℕ) (u : ℝ) := damped g (jumpPower n) u / ((n+1).factorial : ℂ)
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) := (laplace_power g n).1.div_const _
  let q : ℝ := ∫ u in Ioi (0:ℝ), Real.exp (-3*u)*jump u
  have hz : laplace 0 jump = (q:ℂ) := by simp only [laplace, damped, damping_zero, ← ofReal_mul, q]; exact integral_ofReal
  have he (n : ℕ) : (∫ u in Ioi (0:ℝ), ‖F n u‖) = q^(n+1)/(n+1).factorial := by
    have ha (u : ℝ) (hu : u ∈ Ioi 0) : ‖F n u‖ = (damped 0 (jumpPower n) u).re / (n+1).factorial := by
      have h := (jumpPower_bounds n hu).1
      dsimp only [F]
      rw [norm_div, damped, norm_mul, norm_damping, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h,
        damped, damping_zero, ← ofReal_mul, ofReal_re, Complex.norm_natCast]
    rw [setIntegral_congr_fun measurableSet_Ioi ha, integral_div]
    have H := Complex.reCLM.integral_comp_comm (laplace_power 0 n).1
    change (∫ u in Ioi (0:ℝ), (damped 0 (jumpPower n) u).re) = (laplace 0 (jumpPower n)).re at H
    rw [H, (laplace_power 0 n).2, hz, ← ofReal_pow, ofReal_re]
  have hsum := ((summable_nat_add_iff 1).mpr (NormedSpace.expSeries_div_hasSum_exp q).summable).congr (fun n => (he n).symm)
  have hf (u : ℝ) : damped g jumpSeries u = ∑' n, F n u := by
    rw [damped, jumpSeries, ofReal_tsum, ← tsum_mul_left]; apply tsum_congr; intro n
    simp only [F, damped, ofReal_div, ofReal_natCast, mul_div_assoc]
  rw [laplace, setIntegral_congr_fun measurableSet_Ioi (fun u _ => hf u), ← integral_tsum_of_summable_integral_norm hi hsum]
  have hterm (n : ℕ) : (∫ u in Ioi (0:ℝ), F n u) = laplace g jump ^ (n+1) / (n+1).factorial := by
    rw [show (∫ u in Ioi (0:ℝ), F n u) = laplace g (jumpPower n)/(n+1).factorial from integral_div .., (laplace_power g n).2]
  simp_rw [hterm]
  have hs := NormedSpace.expSeries_div_hasSum_exp (laplace g jump)
  rw [← Complex.exp_eq_exp_ℂ] at hs
  simpa using hs.summable.sum_add_tsum_nat_add 1 |>.trans hs.tsum_eq

end Fujii.FifthOrder
