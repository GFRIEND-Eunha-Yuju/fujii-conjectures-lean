import Fujii.FifthOrderSymbol
import Fujii.FifthOrderCorrection
import Fujii.MellinShift

/-! Pointwise Mellin inversion of the positive jump representation. -/
noncomputable section
open Set MeasureTheory Complex Filter
namespace Fujii.FifthOrder

private def invTerm (t g : ℝ) : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ) * ((t:ℂ)^(-vertical 3 g) * weightSymbol g)

private lemma continuous_linePower {t : ℝ} (ht : 0 < t) :
    Continuous (fun g : ℝ => (t:ℂ)^(-vertical 3 g)) :=
  (by unfold vertical; fun_prop : Continuous (fun g : ℝ => -vertical 3 g)).const_cpow (Or.inl (ofReal_ne_zero.mpr ht.ne'))

private lemma continuous_invTerm {t : ℝ} (ht : 0 < t) : Continuous (invTerm t) :=
  continuous_const.mul ((continuous_linePower ht).mul continuous_weightSymbol)

private lemma integrable_invTerm {t : ℝ} (ht : 0 < t) : Integrable (invTerm t) := by
  have h : ∀ᵐ g : ℝ, ‖(t:ℂ)^(-vertical 3 g)‖ ≤ t^(-(3:ℝ)) :=
    .of_forall fun g => by simp [norm_cpow_eq_rpow_re_of_pos ht]
  exact (integrable_weightSymbol.bdd_mul (continuous_linePower ht).aestronglyMeasurable h).const_mul _

private lemma integral_invTerm {t : ℝ} (ht : 0 < t) : (∫ g : ℝ, invTerm t g) = (weight t : ℂ) := by
  simpa only [invTerm, integral_const_mul, Complex.real_smul] using invert_weight ht

private lemma translate_invTerm {t : ℝ} (ht : 0 < t) (g u : ℝ) :
    invTerm t g * damped g jumpSeries u = invTerm (t*Real.exp u) g * (jumpSeries u:ℂ) := by
  have hd : ((Real.exp u:ℝ):ℂ)^(-vertical 3 g) = damping g u := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← ofReal_log (Real.exp_pos _).le, Real.log_exp, damping, mul_comm]
  rw [invTerm, invTerm, ofReal_mul, mul_cpow_ofReal_nonneg ht.le (Real.exp_pos _).le, hd, damped]; ring

/-- The product-space norm majorant separates the frequency and the jump variable. -/
private lemma integrable_pair {t : ℝ} (ht : 0 < t) :
    Integrable (Function.uncurry (fun g u : ℝ => invTerm t g * damped g jumpSeries u))
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (fun p : ℝ × ℝ => invTerm t p.1 * damped p.1 jumpSeries p.2) :=
    ((continuous_invTerm ht).measurable.comp measurable_fst).mul
      ((by unfold damping vertical; fun_prop : Measurable (fun p : ℝ × ℝ => damping p.1 p.2)).mul
        (Complex.measurable_ofReal.comp (measurable_jumpSeries.comp measurable_snd)))
  apply ((integrable_invTerm ht).norm.mul_prod (integrable_damped_series 0).norm).mono' hm.aestronglyMeasurable
  filter_upwards with p
  change ‖invTerm t p.1 * damped p.1 jumpSeries p.2‖ ≤ ‖invTerm t p.1‖ * ‖damped 0 jumpSeries p.2‖
  simp only [damped, norm_mul, norm_damping, le_refl]

private lemma integral_jump_piece {t : ℝ} (ht : 0 < t) :
    Integrable (fun g : ℝ => invTerm t g * laplace g jumpSeries) ∧
    (∫ g : ℝ, invTerm t g * laplace g jumpSeries) = (correction t : ℂ) := by
  have hi := integrable_pair ht
  have hleft (g : ℝ) : (∫ u in Ioi (0:ℝ), invTerm t g * damped g jumpSeries u) = invTerm t g * laplace g jumpSeries :=
    integral_const_mul ..
  have hright (u : ℝ) : (∫ g : ℝ, invTerm t g * damped g jumpSeries u) = ((weight (t*Real.exp u)*jumpSeries u:ℝ):ℂ) := by
    simp_rw [translate_invTerm ht]; rw [integral_mul_const, integral_invTerm (mul_pos ht (Real.exp_pos _)), ofReal_mul]
  refine ⟨hi.integral_prod_left.congr (.of_forall hleft), ?_⟩
  calc _ = ∫ g : ℝ, ∫ u in Ioi (0:ℝ), invTerm t g * damped g jumpSeries u :=
           integral_congr_ae (.of_forall fun g => (hleft g).symm)
       _ = ∫ u in Ioi (0:ℝ), ∫ g : ℝ, invTerm t g * damped g jumpSeries u := integral_integral_swap hi
       _ = ∫ u in Ioi (0:ℝ), ((weight (t*Real.exp u) * jumpSeries u : ℝ) : ℂ) :=
           setIntegral_congr_fun measurableSet_Ioi fun u _ => hright u
       _ = _ := integral_ofReal

/-- The true inverse Mellin kernel is the atom plus the positive jump correction. -/
theorem inverseKernel_eq_weight_add_correction {t : ℝ} (ht : 0 < t) :
    inverseKernel 1 (1/5) t = ((scale * (weight t + correction t) : ℝ) : ℂ) := by
  rw [inverseKernel_eq_line (σ:=3) one_pos (by norm_num) ht (by norm_num)]
  change (1/(2*Real.pi):ℝ) • (∫ g : ℝ, (t:ℂ)^(-vertical 3 g) * mellinSymbol 1 (1/5) (vertical 3 g)) = _
  rw [Complex.real_smul, ← integral_const_mul]
  calc _ = ∫ g : ℝ, (scale : ℂ) * (invTerm t g + invTerm t g * laplace g jumpSeries) := by
           apply integral_congr_ae; filter_upwards with g
           rw [symbol_factorization, invTerm]; ring
       _ = _ := by
           rw [integral_const_mul, integral_add (integrable_invTerm ht) (integral_jump_piece ht).1,
             integral_invTerm ht, (integral_jump_piece ht).2, ofReal_mul, ofReal_add]

end Fujii.FifthOrder
