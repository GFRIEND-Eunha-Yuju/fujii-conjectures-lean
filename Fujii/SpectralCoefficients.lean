import Fujii.PhaseMean

/-! The constant and nonconstant Fourier coefficients of the normalized race profile. -/
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace Fujii

private lemma phase_integrable {E : Type*} [NormedAddCommGroup E] {f : BetaPhaseGroup → E}
    (hf : Continuous f) : Integrable f betaPhaseMeasure := by
  simpa using (hf.continuousOn.integrableOn_compact (μ := betaPhaseMeasure) isCompact_univ)

private lemma phaseWave_coefficient (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (χ : BetaPhaseSpace → Circle) (hc : Continuous χ) (hm : ∀ u v, χ (u*v) = χ u * χ v)
    (t : ℝ) (horbit : ∀ y, χ (betaPhaseOrbit y) = Circle.exp (t*y)) :
    (∫ v : BetaPhaseGroup, phaseWave a r v.val * (χ v.val : ℂ) ∂betaPhaseMeasure) =
      ∑' ρ : StripZero, if ρ.val.im + t = 0 then (zeroMultiplicity ρ : ℂ) * mellinSymbol a r (vertical (1/2) ρ.val.im) else 0 := by
  let c (ρ : StripZero) : ℂ := (zeroMultiplicity ρ : ℂ) * mellinSymbol a r (vertical (1/2) ρ.val.im)
  let f (ρ : StripZero) (v : BetaPhaseGroup) := c ρ * (v.val ρ : ℂ) * (χ v.val : ℂ)
  have hnorm (ρ : StripZero) (v : BetaPhaseGroup) : ‖f ρ v‖ = ‖c ρ‖ := by simp [f]
  have hsum : Summable fun ρ ↦ ∫ v : BetaPhaseGroup, ‖f ρ v‖ ∂betaPhaseMeasure := by
    simpa only [hnorm, integral_const, probReal_univ, one_smul, c, norm_mul, Complex.norm_natCast] using
      (betaZero_symbol_norm_summable hRH ha hr (by norm_num : (0:ℝ) < 1/2))
  have hint (ρ : StripZero) : Integrable (f ρ) betaPhaseMeasure := by
    apply phase_integrable
    exact (continuous_const.mul (continuous_subtype_val.comp ((continuous_apply ρ).comp continuous_subtype_val))).mul
      (continuous_subtype_val.comp (hc.comp continuous_subtype_val))
  have he (v : BetaPhaseGroup) : phaseWave a r v.val * (χ v.val : ℂ) = ∑' ρ, f ρ v := by
    unfold phaseWave; rw [← tsum_mul_right]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  apply tsum_congr
  intro ρ
  have hpair := phase_integral_character (fun u ↦ u ρ * χ u) ((continuous_apply ρ).mul hc)
    (by intro u v; simp [hm, mul_mul_mul_comm]) (ρ.val.im+t) (by intro y; rw [horbit, betaPhaseOrbit, add_mul, Circle.exp_add])
  change (∫ v : BetaPhaseGroup, c ρ * (v.val ρ : ℂ) * (χ v.val : ℂ) ∂betaPhaseMeasure) = _
  simp only [Circle.coe_mul] at hpair
  simp_rw [mul_assoc]
  rw [integral_const_mul, hpair]
  split_ifs <;> simp [c]

private lemma continuous_groupWave (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Continuous (fun v : BetaPhaseGroup ↦ phaseWave a r v.val) := by
  let f (ρ : StripZero) (v : BetaPhaseGroup) : ℂ := (zeroMultiplicity ρ : ℂ) *
    mellinSymbol a r (vertical (1/2) ρ.val.im) * (v.val ρ : ℂ)
  change Continuous (fun v : BetaPhaseGroup ↦ ∑' ρ, f ρ v)
  apply continuous_tsum (f := f) _ (betaZero_symbol_norm_summable hRH ha hr (by norm_num : (0:ℝ) < 1/2))
  · intro ρ v; simp only [f, norm_mul, Complex.norm_natCast, Circle.norm_coe, mul_one, le_refl]
  · intro ρ
    have hu : Continuous (fun v : BetaPhaseGroup ↦ (v.val ρ : ℂ)) :=
      continuous_subtype_val.comp ((continuous_apply ρ).comp continuous_subtype_val)
    exact continuous_const.mul hu

private lemma coe_phaseProfile {a : ℝ} (ha : 0 < a) (r : ℝ) (v : BetaPhaseGroup) :
    (phaseProfile a r v.val : ℂ) = -1 - (2 / ((mellinSymbol a r (1/2)).re : ℂ)) * phaseWave a r v.val := by
  have hc : 0 < (mellinSymbol a r (1/2)).re := by
    convert symbol_axis_re_pos ha (by norm_num : (0:ℝ) < 1/2) r using 2 <;> norm_num
  have hC : ((mellinSymbol a r (1/2)).re : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  simp only [phaseProfile, sub_re, div_ofNat_re, neg_re, ofReal_div, ofReal_mul, ofReal_ofNat,
    ofReal_sub, ofReal_neg, conj_eq_iff_re.mp (phaseWave_real ha r v)]
  field_simp

private theorem profile_coefficient (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (χ : BetaPhaseSpace → Circle) (hc : Continuous χ) (hm : ∀ u v, χ (u*v) = χ u * χ v)
    (t : ℝ) (horbit : ∀ y, χ (betaPhaseOrbit y) = Circle.exp (t*y)) :
    (∫ v : BetaPhaseGroup, (phaseProfile a r v.val : ℂ) * (χ v.val : ℂ) ∂betaPhaseMeasure) =
      -(if t = 0 then 1 else 0) - (2 / ((mellinSymbol a r (1/2)).re : ℂ)) *
       ∑' ρ : StripZero, if ρ.val.im + t = 0 then (zeroMultiplicity ρ : ℂ) * mellinSymbol a r (vertical (1/2) ρ.val.im) else 0 := by
  let D : ℂ := 2 / ((mellinSymbol a r (1/2)).re : ℂ)
  have hχ : Continuous fun v : BetaPhaseGroup ↦ (χ v.val : ℂ) := continuous_subtype_val.comp (hc.comp continuous_subtype_val)
  have hI : Integrable (fun v : BetaPhaseGroup ↦ D * (phaseWave a r v.val * (χ v.val : ℂ))) betaPhaseMeasure :=
    phase_integrable (continuous_const.mul ((continuous_groupWave hRH ha hr).mul hχ))
  have hneg : Integrable (fun v : BetaPhaseGroup ↦ -(χ v.val : ℂ)) betaPhaseMeasure := phase_integrable hχ.neg
  simp_rw [coe_phaseProfile ha r, sub_mul, neg_one_mul, mul_assoc]
  rw [integral_sub hneg hI, integral_neg, integral_const_mul,
    phase_integral_character χ hc hm t horbit, phaseWave_coefficient hRH ha hr χ hc hm t horbit]

/-- On the compact group the paper's normalized profile has Haar mean exactly `-1`. -/
theorem phaseProfile_mean (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ v : BetaPhaseGroup, phaseProfile a r v.val ∂betaPhaseMeasure) = -1 := by
  have h := profile_coefficient hRH ha hr (fun _ ↦ 1) continuous_const (by simp) 0 (by simp)
  have he : (∫ v : BetaPhaseGroup, (phaseProfile a r v.val : ℂ) ∂betaPhaseMeasure) = (-1 : ℂ) := by
    simpa [stripZero_im_ne_zero] using h
  rw [integral_complex_ofReal] at he
  exact_mod_cast he

/-- At a nontrivial zero the coefficient is exactly `-2 m M(c+iγ)/M(c)`. -/
theorem phaseProfile_fourierCoefficient (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (z : StripZero) :
    (∫ v : BetaPhaseGroup, (phaseProfile a r v.val : ℂ) * conj (v.val z : ℂ) ∂betaPhaseMeasure) =
    -(2 / ((mellinSymbol a r (1/2)).re : ℂ)) * ((zeroMultiplicity z : ℂ) * mellinSymbol a r (vertical (1/2) z.val.im)) := by
  classical
  have hinj (ρ : StripZero) : ρ.val.im + -z.val.im = 0 ↔ ρ = z := by
    constructor
    · intro he; exact Subtype.ext (Complex.ext ((re_stripZero hRH ρ).trans (re_stripZero hRH z).symm) (by linarith))
    · rintro rfl; ring
  have h := profile_coefficient hRH ha hr (fun u ↦ (u z)⁻¹) (continuous_apply z).inv (by intros; simp [mul_comm])
    (-z.val.im) (by intro y; simp [betaPhaseOrbit])
  simp only [Circle.coe_inv_eq_conj, neg_eq_zero, if_neg (stripZero_im_ne_zero z), hinj, neg_zero, zero_sub] at h
  rw [tsum_eq_single z (fun b hb ↦ if_neg hb), if_pos rfl] at h
  simpa only [neg_mul] using h

/-- Nonpositivity of the normalized profile bounds every nonconstant Fourier coefficient by one. -/
theorem coefficient_le_one_of_nonpos (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (z : StripZero)
    (hn : ∀ v : BetaPhaseGroup, phaseProfile a r v.val ≤ 0) :
    2 * (zeroMultiplicity z : ℝ) * (gammaRatio a (1/2) z.val.im)^r ≤ 1 := by
  have hb := norm_integral_le_integral_norm (μ := betaPhaseMeasure)
    (fun v : BetaPhaseGroup ↦ (phaseProfile a r v.val : ℂ) * conj (v.val z : ℂ))
  simp only [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (hn _), integral_neg, phaseProfile_mean hRH ha hr, neg_neg] at hb
  rw [phaseProfile_fourierCoefficient hRH ha hr z] at hb
  have hc := symbol_axis_re_pos ha (by norm_num : (0:ℝ) < 1/2) r
  have hid := norm_symbol_div_center ha (by norm_num : (0:ℝ) < 1/2) r z.val.im
  norm_num only [ofReal_div, ofReal_one, ofReal_ofNat] at hc hid
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, Complex.norm_natCast] at hb
  rw [← hid]
  convert hb using 1 <;> ring

end Fujii
