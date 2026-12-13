import Fujii.FifthOrderSeries
import Fujii.FifthOrderTaylor

/-! The positive jump correction and an integrable majorant for every positive scale. -/
noncomputable section
open Set MeasureTheory
namespace Fujii.FifthOrder

/-- The continuous part of the convolution, with the atom at zero omitted. -/
def correction (t : ℝ) : ℝ := ∫ u in Ioi (0:ℝ), weight (t * Real.exp u) * jumpSeries u

/-- Integrand after the change of variables `x = t * exp u`. -/
def correctionDensity (t x : ℝ) : ℝ := x * Real.exp (-(x^5/5)) * jumpSeries (Real.log x - Real.log t)

lemma correction_change {t : ℝ} (ht : 0 < t) : correction t = ∫ x in Ioi t, correctionDensity t x := by
  let f := fun x : ℝ => Real.log x - Real.log t
  have hd (x : ℝ) (hx : x ∈ Ioi t) : HasDerivWithinAt f x⁻¹ (Ioi t) x :=
    ((Real.hasDerivAt_log (ht.trans hx).ne').sub_const (Real.log t)).hasDerivWithinAt
  have hmono : StrictMonoOn f (Ioi t) := fun x hx y _ h => sub_lt_sub_right (Real.log_lt_log (ht.trans hx) h) _
  have him : f '' Ioi t = Ioi 0 := by
    ext u; constructor
    · rintro ⟨x,hx,rfl⟩; exact sub_pos.mpr (Real.log_lt_log ht hx)
    · intro hu
      refine ⟨t*Real.exp u, ?_, ?_⟩
      · exact lt_mul_of_one_lt_right ht (Real.one_lt_exp_iff.mpr hu)
      · simp [f, Real.log_mul ht.ne' (Real.exp_pos u).ne']
  rw [correction, ← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hmono.injOn]
  apply setIntegral_congr_fun measurableSet_Ioi; intro x hx
  have hx0 := ht.trans hx
  have he : t*Real.exp (f x) = x := by
    rw [show f x = Real.log x - Real.log t by rfl, Real.exp_sub, Real.exp_log hx0, Real.exp_log ht]; field_simp
  dsimp only
  rw [he, abs_of_pos (inv_pos.mpr hx0), smul_eq_mul, weight, correctionDensity]
  dsimp only [f]; field_simp <;> ring

lemma correctionDensity_nonneg {t x : ℝ} (ht : 0 < t) (hx : t < x) : 0 ≤ correctionDensity t x := by
  have hu := sub_pos.mpr (Real.log_lt_log ht hx)
  exact mul_nonneg (mul_nonneg (ht.trans hx).le (Real.exp_pos _).le) ((jump_bounds hu).1.le.trans (jumpSeries_bounds hu).1)

lemma correctionDensity_le {t x : ℝ} (ht : 0 < t) (hx : t < x) :
    correctionDensity t x ≤ ((7/32)/t^3) * (x^4 * Real.exp (-(x^5/5))) := by
  let u := Real.log x - Real.log t
  have hu : 0 < u := sub_pos.mpr (Real.log_lt_log ht hx)
  have hex : Real.exp u = x/t := by simp [u, Real.exp_sub, Real.exp_log (ht.trans hx), Real.exp_log ht]
  have hb := (jumpSeries_bounds hu).2
  have he : Real.exp ((7/64)*u) ≤ (x/t)^3 := calc
    _ ≤ Real.exp ((3:ℕ)*u) := Real.exp_le_exp.mpr (by push_cast; linarith)
    _ = _ := by rw [Real.exp_nat_mul, hex]
  change x * Real.exp (-(x^5/5)) * jumpSeries u ≤ _
  calc _ ≤ (x*Real.exp (-(x^5/5))) * ((7/32)*(x/t)^3) :=
           mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left he (by norm_num))) (mul_nonneg (ht.trans hx).le (Real.exp_pos _).le)
       _ = _ := by field_simp <;> ring

lemma integrable_correctionDensity {t : ℝ} (ht : 0 < t) : IntegrableOn (correctionDensity t) (Ioi t) := by
  have hm : Measurable (correctionDensity t) :=
    (by fun_prop : Measurable (fun x : ℝ => x*Real.exp (-(x^5/5)))).mul
      (measurable_jumpSeries.comp (Real.measurable_log.sub measurable_const))
  apply ((fourth_moment (a:=t)).1.const_mul ((7/32)/t^3)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (correctionDensity_nonneg ht hx)] using correctionDensity_le ht hx

lemma correction_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ correction t := by
  rw [correction_change ht]; exact setIntegral_nonneg measurableSet_Ioi (fun _ => correctionDensity_nonneg ht)

/-- The derivative of the quintic exponential integrates the fourth moment exactly. -/
theorem correction_le {t : ℝ} (ht : 0 < t) : correction t ≤ ((7/32)/t^3) * Real.exp (-(t^5/5)) := by
  rw [correction_change ht, ← (fourth_moment (a:=t)).2, ← integral_const_mul]
  exact setIntegral_mono_on (integrable_correctionDensity ht) (fourth_moment.1.const_mul _) measurableSet_Ioi
    (fun _ hx => correctionDensity_le ht hx)

end Fujii.FifthOrder
