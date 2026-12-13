import Fujii.CriticalScale
import Fujii.DigammaDifference

/-! At the central abscissa the derivative of the leading profile is a multiple of the
profile plus the integral of its differences along the backward orbit. At a zero maximum
the first summand vanishes and the integral is strictly positive. -/
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace Fujii

private abbrev center : ℝ := 1 / 2
private theorem center_pos : 0 < center := by norm_num [center]
private def coeff (a r : ℝ) (u : BetaPhaseSpace) (z : StripZero) : ℂ :=
  (zeroMultiplicity z : ℂ) * mellinSymbol a r (vertical center z.val.im) * (u z : ℂ)

private lemma coeff_norm (a r : ℝ) (u : BetaPhaseSpace) (z : StripZero) :
    ‖coeff a r u z‖ = (zeroMultiplicity z : ℝ) * ‖mellinSymbol a r (vertical center z.val.im)‖ := by
  simp [coeff]

private lemma summable_coeff (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u : BetaPhaseSpace) :
    Summable (coeff a r u) := (betaZero_symbol_norm_summable hRH ha hr center_pos).of_norm_bounded
      fun z ↦ (coeff_norm a r u z).le

/-- The first absolute ordinate moment includes the analytic multiplicity of each zero. -/
theorem betaZero_symbol_firstMoment (hRH : RH4) {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    Summable fun z : StripZero ↦ (zeroMultiplicity z : ℝ) * ‖mellinSymbol a r (vertical σ z.val.im)‖ * |z.val.im| := by
  obtain ⟨C,hC,hb⟩ := mellinSymbol_polyBound ha hσ hr 4
  apply ((betaZero_weight_summable hRH).mul_left C).of_nonneg_of_le (fun _ ↦ by positivity)
  intro z
  have h : 0 < 1 + |z.val.im| := by positivity
  calc
    _ ≤ ((zeroMultiplicity z : ℝ) * (C / (1 + |z.val.im|)^4)) * (1 + |z.val.im|) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)) (by linarith) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp

private def jumpTerm (a r : ℝ) (u : BetaPhaseSpace) (z : StripZero) (v : ℝ) : ℂ :=
  -(coeff a r u z) * digammaLaplaceKernel a center z.val.im v
private def jumpWeight (a v : ℝ) := Real.exp (-center*v) / (1 - Real.exp (-a*v))
private def leadDifference (a r : ℝ) (u : BetaPhaseSpace) (v : ℝ) :=
  phaseLead a r u - phaseLead a r (u * betaPhaseOrbit (-v))

private lemma jumpWeight_pos {a v : ℝ} (ha : 0 < a) (hv : 0 < v) : 0 < jumpWeight a v := by
  apply div_pos (Real.exp_pos _) (sub_pos.mpr ?_)
  exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) hv)

private lemma continuous_leadDifference (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u : BetaPhaseSpace) :
    Continuous (leadDifference a r u) := continuous_const.sub <| (continuous_phaseLead hRH ha hr).comp <|
      continuous_const.mul (continuous_betaPhaseOrbit.comp continuous_neg)

private lemma integral_jump_terms (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u : BetaPhaseSpace) :
    HasSum (fun z ↦ ∫ v in Ioi (0:ℝ), jumpTerm a r u z v) (∫ v in Ioi (0:ℝ), ∑' z, jumpTerm a r u z v) := by
  apply hasSum_integral_of_summable_integral_norm (fun z ↦ integrableOn_const_mul_digammaLaplaceKernel ha center_pos _ _)
  apply (((betaZero_symbol_firstMoment hRH ha hr center_pos).mul_right (2/center+1/a)).mul_right (2/center)).of_nonneg_of_le
    (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
  intro z
  simpa only [norm_neg, coeff_norm] using integral_norm_const_mul_digammaLaplaceKernel_le ha center_pos z.val.im (-(coeff a r u z))

private lemma jump_sum (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u : BetaPhaseSpace) (v : ℝ) :
    (∑' z, jumpTerm a r u z v) = (phaseWave a r (u * betaPhaseOrbit (-v)) - phaseWave a r u) * (jumpWeight a v : ℂ) := by
  let w := u * betaPhaseOrbit (-v)
  have he (z : StripZero) : jumpTerm a r u z v = (coeff a r w z - coeff a r u z) * (jumpWeight a v : ℂ) := by
    have hphase : ((betaPhaseOrbit (-v) z : Circle) : ℂ) = Complex.exp (-((z.val.im:ℂ)*I) * v) := by
      rw [betaPhaseOrbit, Circle.coe_exp]; push_cast; congr 1; ring
    simp only [jumpTerm, coeff, w, Pi.mul_apply, Circle.coe_mul, hphase, digammaLaplaceKernel, jumpWeight]
    ring
  simp_rw [he]
  rw [tsum_mul_right, (summable_coeff hRH ha hr w).tsum_sub (summable_coeff hRH ha hr u)]
  rfl

private lemma jump_sum_real (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u : BetaPhaseGroup) (v : ℝ) :
    (∑' z, jumpTerm a r u.val z v) = ((leadDifference a r u.val v * jumpWeight a v : ℝ) : ℂ) := by
  let w : BetaPhaseGroup := ⟨u.val * betaPhaseOrbit (-v), betaPhaseGroup.mul_mem u.property (betaPhaseOrbit_mem_group _)⟩
  have hu := conj_eq_iff_re.mp (phaseWave_real ha r u)
  have hw := conj_eq_iff_re.mp (phaseWave_real ha r w)
  rw [jump_sum hRH ha hr]
  change (phaseWave a r w.val - phaseWave a r u.val) * _ = _
  rw [← hu, ← hw, ← ofReal_sub, ← ofReal_mul]
  congr 2
  simp only [leadDifference, phaseLead, sub_re]; dsimp [w]; ring

private lemma leadDifference_integrable (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (u : BetaPhaseGroup) :
    IntegrableOn (fun v ↦ leadDifference a r u.val v * jumpWeight a v) (Ioi 0) := by
  let A (z : StripZero) := ‖coeff a r u.val z‖ * |z.val.im| * (2/center+1/a)
  have hA : Summable A := by simpa only [A, coeff_norm] using (betaZero_symbol_firstMoment hRH ha hr center_pos).mul_right (2/center+1/a)
  apply ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos center_pos)) 0).const_mul (∑' z, A z)).mono'
  · apply Measurable.aestronglyMeasurable
    apply (continuous_leadDifference hRH ha hr u.val).measurable.mul
    unfold jumpWeight; fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    let E := Real.exp (-(center/2)*v)
    have hb (z : StripZero) : ‖jumpTerm a r u.val z v‖ ≤ A z * E := by
      rw [jumpTerm, norm_mul, norm_neg]
      simpa only [A,E,mul_assoc] using mul_le_mul_of_nonneg_left (norm_digammaLaplaceKernel_le ha center_pos z.val.im hv) (norm_nonneg (coeff a r u.val z))
    rw [← Complex.norm_real, ← jump_sum_real hRH ha hr u v]
    have hs := hA.mul_right E
    apply (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb)).trans
    simpa only [tsum_mul_right] using (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb).tsum_le_tsum hb hs

private lemma derivative_coeff_split {a : ℝ} (ha : 0 < a) (r : ℝ) (u : BetaPhaseSpace) (z : StripZero) :
    (zeroMultiplicity z : ℂ) * deriv (mellinSymbol a r) (vertical center z.val.im) * (u z : ℂ) =
      coeff a r u z * ((r : ℂ) * digamma ((center : ℂ) / a) / a) - (r : ℂ) * ∫ v in Ioi (0:ℝ), jumpTerm a r u z v := by
  rw [(hasDerivAt_mellinSymbol_digamma ha r (show 0 < (vertical center z.val.im).re by rw [vertical_re]; exact center_pos)).deriv]
  simp only [jumpTerm, integral_const_mul, ← digammaDifference_eq_integral ha center_pos, coeff, vertical]
  ring

/-- At each phase with vanishing central profile the remaining derivative is the
integral of the backward differences of the unnormalized profile. -/
theorem phaseSlope_at_zero_eq_integral (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (u : BetaPhaseGroup) (hu : phaseProfile a r u.val = 0) :
    phaseSlope a r u.val = r * ∫ v in Ioi (0:ℝ),
      (phaseLead a r u.val - phaseLead a r (u.val * betaPhaseOrbit (-v))) *
      (Real.exp (-(1/2 : ℝ)*v) / (1-Real.exp (-a*v))) := by
  let d : ℂ := (r : ℂ) * digamma ((center : ℂ) / a) / a
  have hsum := integral_jump_terms hRH ha hr u.val
  have hW : phaseDerivativeWave a r u.val = phaseWave a r u.val * d - (r : ℂ) * (∫ v in Ioi (0:ℝ), ∑' z, jumpTerm a r u.val z v) := by
    unfold phaseDerivativeWave
    simp_rw [derivative_coeff_split ha r u.val]
    rw [((summable_coeff hRH ha hr u.val).mul_right d).tsum_sub (hsum.summable.mul_left (r:ℂ)), tsum_mul_right, tsum_mul_left, hsum.tsum_eq]
    rfl
  have hzero : -(mellinSymbol a r (center : ℂ))/2 - phaseWave a r u.val = 0 := by
    have hRe := phaseLead_eq_profile ha r u.val
    rw [hu,zero_mul,zero_div] at hRe
    have hreal : ((phaseWave a r u.val).re : ℂ) = phaseWave a r u.val := conj_eq_iff_re.mp (phaseWave_real ha r u)
    have haux := mellinSymbol_real ha center_pos r
    have hc : (center : ℂ) = (1/2:ℂ) := by norm_num [center]
    change (-mellinSymbol a r (1/2) / 2 - phaseWave a r u.val).re = 0 at hRe
    rw [← hc, haux, ← hreal] at hRe
    rw [haux, ← hreal]; apply Complex.ext
    · exact hRe
    · simp
  have hdc := (hasDerivAt_mellinSymbol_digamma ha r (z := (center:ℂ)) center_pos).deriv
  have hc : (center : ℂ) = (1/2:ℂ) := by norm_num [center]
  change deriv (mellinSymbol a r) (center : ℂ) = mellinSymbol a r (center : ℂ) * d at hdc
  have hi : (∫ v in Ioi (0:ℝ), ∑' z, jumpTerm a r u.val z v) = ((∫ v in Ioi (0:ℝ), leadDifference a r u.val v * jumpWeight a v : ℝ) : ℂ) := by
    simp_rw [jump_sum_real hRH ha hr u]; exact integral_ofReal
  unfold phaseSlope
  have halg (A B D E : ℂ) : -(A * D) / 2 - (B * D - E) = (-A/2 - B)*D + E := by ring
  rw [← hc, hdc, hW, hi, halg, hzero, zero_mul, zero_add, ← ofReal_mul, ofReal_re]
  rfl

/-- At a central maximum of value zero, the actual spectral slope is strictly positive. -/
theorem phaseSlope_pos_at_zero_maximum (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hpeak : normalizedRaceSup a r = 0) (u : BetaPhaseGroup) (hu : phaseProfile a r u.val = 0) :
    0 < phaseSlope a r u.val := by
  rw [phaseSlope_at_zero_eq_integral hRH ha hr u hu]
  apply mul_pos hr
  let f := fun v ↦ leadDifference a r u.val v * jumpWeight a v
  change 0 < ∫ v in Ioi (0:ℝ), f v
  have hu' : phaseLead a r u.val = 0 := by rw [phaseLead_eq_profile ha, hu, zero_mul, zero_div]
  have hnl (v : ℝ) : 0 ≤ leadDifference a r u.val v := by
    let w : BetaPhaseGroup := ⟨u.val * betaPhaseOrbit (-v), betaPhaseGroup.mul_mem u.property (betaPhaseOrbit_mem_group _)⟩
    have h := (phaseProfile_le_peak hRH ha hr w).trans_eq hpeak
    change 0 ≤ phaseLead a r u.val - phaseLead a r w.val
    rw [hu',zero_sub, neg_nonneg, phaseLead_eq_profile ha]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (mellinSymbol_center_re_pos ha r).le) (by norm_num)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact mul_nonneg (hnl v) (jumpWeight_pos ha hv).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnn (leadDifference_integrable hRH ha hr u)).mpr
  let O := Ioi (0:ℝ) ∩ {v | 0 < leadDifference a r u.val v}
  have hO : IsOpen O := isOpen_Ioi.inter (isOpen_lt continuous_const (continuous_leadDifference hRH ha hr _))
  obtain ⟨t,ht,hneg⟩ := negative_backward_translate_of_zero hRH ha hr u hu
  have ht' : 0 < leadDifference a r u.val t := by
    unfold leadDifference
    rw [hu', zero_sub, neg_pos, phaseLead_eq_profile ha]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (mellinSymbol_center_re_pos ha r)) (by norm_num)
  exact (hO.measure_pos volume ⟨t, ht, ht'⟩).trans_le (measure_mono (fun v hv ↦ ⟨(mul_pos hv.2 (jumpWeight_pos ha hv.1)).ne', hv.1⟩))

/-- Quantitative endpoint of Lemma 3.2 at every positive order of zero peak. -/
theorem critical_log_bound (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hpeak : normalizedRaceSup a r = 0) :
    ∃ c > 0, ∀ᶠ y : ℝ in atTop, y^2 * Real.exp (-y/2) * fractionalRace a r (Real.exp y) ≤ -c :=
  critical_log_bound_of_phaseSlope hRH ha hr hpeak (phaseSlope_pos_at_zero_maximum hRH ha hr hpeak)

theorem fractionalRace_tendsto_atBot_of_normalized_zero (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hpeak : normalizedRaceSup a r = 0) : Tendsto (fractionalRace a r) atTop atBot := by
  obtain ⟨c,hc,h⟩ := critical_log_bound hRH ha hr hpeak
  exact atBot_of_critical_log_bound hc h

end Fujii
