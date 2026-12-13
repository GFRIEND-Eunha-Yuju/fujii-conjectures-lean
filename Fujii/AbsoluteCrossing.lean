import Fujii.OpenQuestions
import Fujii.SharpnessFine

/-! # The absolute-value crossing on Fujii's exponential slice

Section 4 sums the Gamma moduli over the positive ordinates with their analytic
multiplicities. The normalized phase coefficients sum over both conjugates.
Under `RH4`, the absolute sum crosses one exactly once, at or below `alphaStar`.
Identifying that crossing with `alphaStar` is equivalent to simultaneous alignment
of all the coefficients in the closure of the common phase orbit.
-/

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ComplexConjugate

namespace Fujii.AbsoluteCrossing

private def weightedGamma (a : ℝ) (z : StripZero) : ℝ :=
  (zeroMultiplicity z : ℝ) * ‖Complex.Gamma (z.val / (a : ℂ))‖

private lemma norm_coefficient_eq_ratio {a : ℝ} (ha : 0 < a) (z : StripZero) :
    ‖normalizedPhaseCoefficients a 1 z‖ =
      2 * (zeroMultiplicity z : ℝ) * gammaRatio a (1 / 2) z.val.im := by
  rw [SharpnessFine.coefficient_one_eq_gamma ha]
  have hΓ : 0 < Real.Gamma ((1 / 2) / a) := Real.Gamma_pos_of_pos (by positivity)
  simp only [norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hΓ, gammaRatio]
  ring

private lemma weightedGamma_eq (hRH : RH4) {a : ℝ} (ha : 0 < a) (z : StripZero) :
    weightedGamma a z = ‖normalizedPhaseCoefficients a 1 z‖ * (Real.Gamma (1 / (2 * a)) / 2) := by
  have hz : vertical (1 / 2) z.val.im = z.val :=
    Complex.ext (by rw [vertical_re, re_stripZero hRH]) (vertical_im _ _)
  have harg : (1 / 2 : ℝ) / a = 1 / (2 * a) := by ring
  have hΓ := (Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / (2 * a) by positivity)).ne'
  rw [norm_coefficient_eq_ratio ha, gammaRatio, hz, harg, weightedGamma]
  field_simp

private lemma summable_weightedGamma (hRH : RH4) {a : ℝ} (ha : 0 < a) : Summable (weightedGamma a) :=
  ((normalizedPhaseCoefficients_summable hRH ha one_pos).mul_right (Real.Gamma (1 / (2 * a)) / 2)).congr
    (fun z ↦ (weightedGamma_eq hRH ha z).symm)

/-- Absolute convergence of the one-sided series occurring in the paper's equation. -/
theorem summable_positive_gamma (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    Summable (fun z : {ρ : StripZero // ρ.val.re = 1 / 2 ∧ 0 < ρ.val.im} ↦
      (zeroMultiplicity z.val : ℝ) * ‖Complex.Gamma (z.val.val / (a : ℂ))‖) :=
  (summable_weightedGamma hRH ha).subtype _

private lemma weightedGamma_reflected (a : ℝ) (z : StripZero) :
    weightedGamma a (reflectedBetaZero z) = weightedGamma a z := by
  unfold weightedGamma
  rw [zeroMultiplicity_reflected, reflectedBetaZero_val,
    ← Complex.conj_ofReal a, ← map_div₀, Complex.Gamma_conj, Complex.norm_conj, Complex.conj_ofReal]

/-- The all-zero coefficient norm sum, multiplied by the central Gamma value, is
four times the positive-ordinate sum with exactly the multiplicities of §4. -/
theorem absolute_sum_mul_gamma_eq (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    (∑' z : StripZero, ‖normalizedPhaseCoefficients a 1 z‖) * Real.Gamma (1 / (2 * a)) =
      4 * (∑' z : {ρ : StripZero // ρ.val.re = 1 / 2 ∧ 0 < ρ.val.im},
        (zeroMultiplicity z.val : ℝ) * ‖Complex.Gamma (z.val.val / (a : ℂ))‖) := by
  classical
  let S : Set StripZero := {ρ | ρ.val.re = 1 / 2 ∧ 0 < ρ.val.im}
  let f := weightedGamma a
  let p := S.indicator f
  let e := reflectedBetaZero_involutive.toPerm reflectedBetaZero
  have hp : Summable p := (summable_weightedGamma hRH ha).indicator _
  have hpair (z : StripZero) : p z + p (e z) = f z := by
    have hz : (e z).val.im = -z.val.im := rfl
    have he : f (e z) = f z := weightedGamma_reflected a z
    simp only [p, Set.indicator_apply, S, mem_ofPred_eq, re_stripZero hRH, true_and, hz, he]
    rcases lt_or_gt_of_ne (stripZero_im_ne_zero z) with h | h <;> simp [h, not_lt.mpr h.le]
  have hsum : (∑' z, p z) + (∑' z, p z) = ∑' z, f z := by
    conv_lhs => rhs; rw [← e.tsum_eq p]
    exact (hp.tsum_add (hp.comp_injective e.injective)).symm.trans (tsum_congr hpair)
  have hnorm : (∑' z, f z) = (∑' z, ‖normalizedPhaseCoefficients a 1 z‖) *
      (Real.Gamma (1 / (2 * a)) / 2) := (tsum_congr (weightedGamma_eq hRH ha)).trans (tsum_mul_right ..)
  change _ = 4 * ∑' z : S, f z.val
  rw [tsum_subtype S f]
  change _ = 4 * ∑' z, p z
  linarith only [hsum.trans hnorm]

/-- Conjecture 1's literal equation at a positive exponent is the normalized
absolute coefficient sum crossing one. -/
theorem gammaEquation_iff_absolute_sum_eq_one (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    OpenQuestions.gammaEquation a ↔ (∑' z : StripZero, ‖normalizedPhaseCoefficients a 1 z‖) = 1 := by
  have hΓ : Real.Gamma (1 / (2 * a)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [OpenQuestions.gammaEquation, ← absolute_sum_mul_gamma_eq hRH ha]
  exact ⟨fun h ↦ mul_right_cancel₀ hΓ (h.trans (one_mul _).symm), fun h ↦ by rw [h, one_mul]⟩

/-- Each positive solution of the one-sided Gamma equation lies at or below the
critical exponent for the common-scale race. -/
theorem le_alphaStar_of_gammaEquation (hRH : RH4) {a : ℝ} (ha : 0 < a)
    (h : OpenQuestions.gammaEquation a) : a ≤ alphaStar :=
  SharpnessFine.le_alphaStar_of_absolute_sum_le_one hRH ha
    ((gammaEquation_iff_absolute_sum_eq_one hRH ha).mp h).le

private lemma re_levyPhase (t v : ℝ) : (levyPhase t v).re = Real.cos (t * v) - 1 := by
  simp [levyPhase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private lemma norm_unit_symbol {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (t : ℝ) :
    ‖mellinSymbol a 1 (vertical σ t) / mellinSymbol a 1 σ‖ = gammaRatio a σ t := by
  have hcenter : ‖mellinSymbol a 1 σ‖ = (mellinSymbol a 1 σ).re := by
    rw [mellinSymbol_real ha hσ, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos (Real.Gamma_pos_of_pos (div_pos hσ ha)) ha) _)]
  rw [norm_div, hcenter, norm_symbol_div_center ha hσ, Real.rpow_one]

/-- At every nonzero ordinate, the normalized Gamma modulus strictly increases
with sharpness on every positive Mellin line. -/
theorem strictMonoOn_gammaRatio_sharpness {σ t : ℝ} (hσ : 0 < σ) (ht : t ≠ 0) :
    StrictMonoOn (fun a : ℝ ↦ gammaRatio a σ t) (Ioi 0) := by
  intro a ha b hb hab
  let D := levyDensityDiff b 1 a 1 σ
  let F (v : ℝ) := levyPhase t v * (D v : ℂ)
  have hD {v : ℝ} (hv : 0 < v) : 0 < D v := levyDensityDiff_pos_of_a_lt ha hab one_pos hv σ
  have hF : IntegrableOn F (Ioi 0) := integrableOn_levyPhase_mul_densityDiff hb ha hσ 1 1 t
  have hre (v : ℝ) : -(F v).re = (1 - Real.cos (t * v)) * D v := by
    simp only [F, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, re_levyPhase]
    ring
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun v ↦ -(F v).re) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with v hv
    rw [hre]
    exact mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hD hv).le
  let U := Ioi (0 : ℝ) ∩ {v | Real.cos (t * v) < 1}
  have hU : IsOpen U := isOpen_Ioi.inter
    (isOpen_lt (Real.continuous_cos.comp (continuous_const.mul continuous_id)) continuous_const)
  have hpoint : U.Nonempty := by
    rcases lt_or_gt_of_ne ht with h | h
    · refine ⟨-Real.pi / t, div_pos_of_neg_of_neg (neg_lt_zero.mpr Real.pi_pos) h, ?_⟩
      change Real.cos (t * (-Real.pi / t)) < 1
      rw [mul_div_cancel₀ _ ht, Real.cos_neg, Real.cos_pi]; norm_num
    · refine ⟨Real.pi / t, div_pos Real.pi_pos h, ?_⟩
      change Real.cos (t * (Real.pi / t)) < 1
      rw [mul_div_cancel₀ _ ht, Real.cos_pi]; norm_num
  have hsupport : U ⊆ Function.support (fun v ↦ -(F v).re) ∩ Ioi (0 : ℝ) := by
    intro v hv
    refine ⟨?_, hv.1⟩
    change -(F v).re ≠ 0
    rw [hre]
    exact (mul_pos (sub_pos.mpr hv.2) (hD hv.1)).ne'
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hF.re.neg).mpr
    ((hU.measure_pos volume hpoint).trans_le (measure_mono hsupport))
  have hreal : (∫ v in Ioi (0 : ℝ), (F v).re) = (∫ v in Ioi (0 : ℝ), F v).re := integral_re hF
  rw [integral_neg, hreal, neg_pos] at hpos
  have hratio : ‖(mellinSymbol a 1 (vertical σ t) / mellinSymbol a 1 σ) /
      (mellinSymbol b 1 (vertical σ t) / mellinSymbol b 1 σ)‖ < 1 := by
    rw [vertical, mellinSymbol_ratio_div_ratio_eq_levyExp hb ha hσ, Complex.norm_exp, Real.exp_lt_one_iff]
    simpa [Complex.add_re, Complex.mul_re, Complex.mul_im, F, D] using hpos
  rw [norm_div, norm_unit_symbol ha hσ, norm_unit_symbol hb hσ] at hratio
  exact (div_lt_one (gammaRatio_pos hb hσ t)).mp hratio

private lemma strictMonoOn_norm_coefficient (z : StripZero) :
    StrictMonoOn (fun a : ℝ ↦ ‖normalizedPhaseCoefficients a 1 z‖) (Ioi 0) := by
  intro a ha b hb hab
  change ‖normalizedPhaseCoefficients a 1 z‖ < ‖normalizedPhaseCoefficients b 1 z‖
  rw [norm_coefficient_eq_ratio ha, norm_coefficient_eq_ratio hb]
  have hmult : 0 < (zeroMultiplicity z : ℝ) := by exact_mod_cast zeroMultiplicity_pos z
  exact mul_lt_mul_of_pos_left (strictMonoOn_gammaRatio_sharpness (by norm_num : (0 : ℝ) < 1 / 2)
    (stripZero_im_ne_zero z) ha hb hab) (mul_pos (by norm_num) hmult)

/-- The full normalized absolute sum is strictly increasing on the positive sharpness axis. -/
theorem strictMonoOn_absolute_sum (hRH : RH4) :
    StrictMonoOn (fun a : ℝ ↦ ∑' z : StripZero, ‖normalizedPhaseCoefficients a 1 z‖) (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨z₀⟩ := stripZero_nonempty
  exact Summable.tsum_lt_tsum (fun z ↦ (strictMonoOn_norm_coefficient z ha hb hab).le)
    (strictMonoOn_norm_coefficient z₀ ha hb hab) (normalizedPhaseCoefficients_summable hRH ha one_pos)
    (normalizedPhaseCoefficients_summable hRH hb one_pos)

private lemma continuousAt_norm_coefficient {a : ℝ} (ha : 0 < a) (z : StripZero) :
    ContinuousAt (fun b : ℝ ↦ ‖normalizedPhaseCoefficients b 1 z‖) a := by
  have hsym {s : ℂ} (hs : 0 < s.re) : ContinuousAt (fun b : ℝ ↦ mellinSymbol b 1 s) a :=
    (continuousAt_mellinSymbol_params (p := (a, 1)) ha hs).comp (f := fun b : ℝ ↦ (b, 1))
      (continuousAt_id.prodMk continuousAt_const)
  unfold normalizedPhaseCoefficients
  have hcenter := hsym (s := 1 / 2) (by norm_num)
  have hvertical := hsym (s := vertical (1 / 2) z.val.im) (by rw [vertical_re]; norm_num)
  exact ((continuousAt_const.div hcenter (mellinSymbol_ne_zero a 1 (1 / 2))).mul
    (continuousAt_const.mul hvertical)).norm

/-- Local domination by the absolute coefficients at any larger sharpness gives continuity. -/
theorem continuousOn_absolute_sum (hRH : RH4) :
    ContinuousOn (fun a : ℝ ↦ ∑' z : StripZero, ‖normalizedPhaseCoefficients a 1 z‖) (Ioi 0) := by
  intro a ha
  apply ContinuousAt.continuousWithinAt
  have hb : 0 < a + 1 := add_pos ha one_pos
  apply tendsto_tsum_of_dominated_convergence (f := fun b z ↦ ‖normalizedPhaseCoefficients b 1 z‖)
    (g := fun z ↦ ‖normalizedPhaseCoefficients a 1 z‖)
    (normalizedPhaseCoefficients_summable hRH hb one_pos)
  · exact fun z ↦ (continuousAt_norm_coefficient ha z).tendsto
  · filter_upwards [Ioi_mem_nhds (show 0 < a from ha), Iio_mem_nhds (show a < a + 1 by linarith)]
      with b h₁ h₂ z
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (strictMonoOn_norm_coefficient z h₁ hb h₂).le

/-- The certified estimates at 10 and 45 bracket the absolute crossing. -/
theorem absolute_sum_endpoint_bounds (hRH : RH4) :
    (∑' z : StripZero, ‖normalizedPhaseCoefficients 10 1 z‖) < 1 ∧
      1 < ∑' z : StripZero, ‖normalizedPhaseCoefficients 45 1 z‖ := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h45 : (0 : ℝ) < 45 := by norm_num
  have hnorm : (∑' z : StripZero, ‖normalizedPhaseCoefficients 10 1 z‖) =
      2 * nonconstantAmplitude 10 1 (1 / 2) := by
    rw [nonconstantAmplitude, ← tsum_mul_left]
    apply tsum_congr
    intro z
    rw [norm_coefficient_eq_ratio h10, ite_eq_right (stripZero_im_ne_zero z), Real.rpow_one, mul_assoc]
  constructor
  · rw [hnorm]
    linarith only [nonconstantAmplitude_ten_le hRH, betaZeroMass_lt_83_div_500 hRH]
  · linarith only [SharpnessFine.peak_add_one_le_absolute_sum hRH h45, normalizedRaceSup_fortyFive_pos hRH]

/-- Section 4's multiplicity-weighted, positive-ordinate equation has a unique positive solution. -/
theorem existsUnique_positive_gammaEquation (hRH : RH4) :
    ∃! a : ℝ, 0 < a ∧ OpenQuestions.gammaEquation a := by
  let A (a : ℝ) := ∑' z : StripZero, ‖normalizedPhaseCoefficients a 1 z‖
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hc : ContinuousOn A (Icc 10 45) :=
    (continuousOn_absolute_sum hRH).mono (fun _ hx ↦ h10.trans_le hx.1)
  obtain ⟨a, ha, he⟩ := intermediate_value_Ioo (by norm_num : (10 : ℝ) ≤ 45) hc
    (show (1 : ℝ) ∈ Ioo (A 10) (A 45) from absolute_sum_endpoint_bounds hRH)
  have hpos : 0 < a := h10.trans ha.1
  refine ⟨a, ⟨hpos, (gammaEquation_iff_absolute_sum_eq_one hRH hpos).mpr he⟩, ?_⟩
  rintro b ⟨hb, hbeq⟩
  exact (strictMonoOn_absolute_sum hRH).injOn hb hpos
    (((gammaEquation_iff_absolute_sum_eq_one hRH hb).mp hbeq).trans he.symm)

/-- The unique crossing lies strictly above 10 and at or below the spectral threshold. -/
theorem bounds_of_gammaEquation (hRH : RH4) {a : ℝ} (ha : 0 < a)
    (he : OpenQuestions.gammaEquation a) : 10 < a ∧ a ≤ alphaStar := by
  refine ⟨?_, le_alphaStar_of_gammaEquation hRH ha he⟩
  by_contra! hle
  have hm := (strictMonoOn_absolute_sum hRH).monotoneOn ha (by norm_num : (0 : ℝ) < 10) hle
  have habs := (gammaEquation_iff_absolute_sum_eq_one hRH ha).mp he
  linarith only [hm, habs, (absolute_sum_endpoint_bounds hRH).1]

/-- The remaining assertion of Conjecture 1 is exactly simultaneous phase alignment
at a single point in the closure of the common orbit. -/
theorem spectralSharpness_iff_phase_alignment (hRH : RH4) :
    OpenQuestions.spectralSharpness ↔ ∃ u ∈ betaOrbitClosure, ∀ z : StripZero,
      (normalizedPhaseCoefficients alphaStar 1 z * (u z : ℂ)).re =
        ‖normalizedPhaseCoefficients alphaStar 1 z‖ := by
  have hpos := alphaStar_pos hRH
  refine Iff.trans ?_ ((gammaEquation_iff_absolute_sum_eq_one hRH hpos).trans
    (SharpnessFine.alphaStar_absolute_eq_one_iff hRH))
  rw [OpenQuestions.spectralSharpness, Set.eq_singleton_iff_unique_mem]
  constructor
  · exact fun h ↦ h.1.2
  · intro he
    refine ⟨⟨hpos, he⟩, fun b hb ↦ ?_⟩
    exact (existsUnique_positive_gammaEquation hRH).unique hb ⟨hpos, he⟩

end Fujii.AbsoluteCrossing
