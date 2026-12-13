import Fujii.FifthOrderTaylor
import Fujii.MellinKernel

/-! The Mellin pair for the quintic comparison weight on the line of real part three. -/
noncomputable section
open Set MeasureTheory Complex
namespace Fujii.FifthOrder

/-- The Mellin transform of `weight`, restricted to the inversion line. -/
def weightSymbol (g : ℝ) : ℂ :=
  Complex.exp ((g:ℂ)*I*Real.log 5/5) * Complex.Gamma (vertical 5 g/5)

private def scaledExp (y : ℝ) : ℂ := (expKernel 1 ((1/5)*y) : ℂ)

private lemma weight_model : (fun x : ℝ => (weight x : ℂ)) =
    fun x : ℝ => (x:ℂ)^(2:ℂ) • scaledExp (x^(5:ℝ)) := by
  funext x
  simp [scaledExp, weight, expKernel, Complex.cpow_ofNat, Real.rpow_ofNat, smul_eq_mul, div_eq_inv_mul]

private lemma scale_phase (g : ℝ) : (((1/5:ℝ):ℂ))^(-(vertical 5 g/5)) =
    5 * Complex.exp ((g:ℂ)*I*Real.log 5/5) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), ← ofReal_log (by norm_num),
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  rw [show ((0 - Real.log 5 : ℝ) : ℂ) * -(vertical 5 g/5) = (Real.log 5 : ℂ) + (g:ℂ)*I*Real.log 5/5 by
    simp only [vertical, ofReal_sub, ofReal_zero, ofReal_ofNat]; ring,
    Complex.exp_add, ← ofReal_exp, Real.exp_log (by norm_num), ofReal_ofNat]

lemma mellin_weight (g : ℝ) : mellin (fun x : ℝ => (weight x : ℂ)) (vertical 3 g) = weightSymbol g := by
  rw [weight_model, mellin_cpow_smul, mellin_comp_rpow, show vertical 3 g+2 = vertical 5 g by
    simp only [vertical, ofReal_ofNat]; ring]
  change |(5:ℝ)|⁻¹ • mellin (fun y : ℝ => (expKernel 1 ((1/5)*y) : ℂ)) (vertical 5 g / (5:ℝ)) = _
  rw [mellin_comp_mul_left (fun u : ℝ => (expKernel 1 u : ℂ)) _ (by norm_num : (0:ℝ)<1/5), expKernel_mellin one_pos (by simp [vertical]),
    ofReal_ofNat, scale_phase, weightSymbol]
  simp [Complex.real_smul]; ring

lemma convergent_weight : MellinConvergent (fun x : ℝ => (weight x : ℂ)) 3 := by
  rw [weight_model, MellinConvergent.cpow_smul, MellinConvergent.comp_rpow (a:=5) (by norm_num)]
  change MellinConvergent (fun y : ℝ => (expKernel 1 ((1/5)*y) : ℂ)) _
  rw [MellinConvergent.comp_mul_left (f:=fun u : ℝ => (expKernel 1 u : ℂ)) (a:=1/5) (by norm_num)]
  exact expKernel_mellinConvergent one_pos (by norm_num)

private lemma gamma_line (g : ℝ) : Complex.Gamma (vertical 5 g/5) = 5 * mellinSymbol 5 1 (vertical 5 g) := by
  rw [mellinSymbol_one (by norm_num : (0:ℝ)<5) (by simp)]; push_cast; ring

lemma continuous_weightSymbol : Continuous weightSymbol := by
  have hc : Continuous (fun g : ℝ => mellinSymbol 5 1 (vertical 5 g)) :=
    (analyticOnNhd_mellinSymbol (by norm_num : (0:ℝ)<5) 1).continuousOn.comp_continuous
      (by unfold vertical; fun_prop) (fun g => by simp [rightHalfPlane])
  unfold weightSymbol; simp_rw [gamma_line]
  exact (by fun_prop : Continuous (fun g : ℝ => Complex.exp ((g:ℂ)*I*Real.log 5/5))).mul (continuous_const.mul hc)

lemma integrable_weightSymbol : Integrable weightSymbol := by
  have hi := (mellinSymbol_verticalIntegrable (by norm_num : (0:ℝ)<5) one_pos (by norm_num : (0:ℝ)<5)).norm.const_mul (5:ℝ)
  apply hi.mono' continuous_weightSymbol.aestronglyMeasurable
  filter_upwards with g
  have hp : (((g:ℂ)*I*(Real.log 5:ℝ)/5):ℂ).re = 0 := by
    rw [div_ofNat_re, mul_re, mul_I_re, ofReal_im, ofReal_im]; ring
  rw [weightSymbol, norm_mul, Complex.norm_exp, hp, gamma_line, norm_mul]
  norm_num [vertical]

/-- Pointwise inversion of the comparison weight. -/
lemma invert_weight {t : ℝ} (ht : 0 < t) :
    (1/(2*Real.pi):ℝ) • (∫ g : ℝ, (t:ℂ)^(-vertical 3 g) * weightSymbol g) = (weight t : ℂ) := by
  have hi : VerticalIntegrable (mellin (fun x : ℝ => (weight x : ℂ))) 3 :=
    integrable_weightSymbol.congr (.of_forall (fun g => (mellin_weight g).symm))
  have h := mellinInv_mellin_eq 3 (fun x : ℝ => (weight x : ℂ)) ht convergent_weight hi (by unfold weight; fun_prop)
  change (1/(2*Real.pi):ℝ) • (∫ g : ℝ, (t:ℂ)^(-vertical 3 g) * mellin (fun x : ℝ => (weight x : ℂ)) (vertical 3 g)) = _ at h
  simpa only [mellin_weight] using h

end Fujii.FifthOrder
