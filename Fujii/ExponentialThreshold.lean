import Fujii.CriticalCurve
import Fujii.ExponentialSlice
import Fujii.SharpnessFortyFive
import Fujii.SharpnessTen

/-! # The threshold on the exponential slice

Under `RH4`, the critical curve crosses order one at a unique positive exponent
`alphaStar`. The strict comparisons at 10 and 45 locate the crossing. Lemma 3.2
then classifies the large-scale behaviour of the exponential prime race, including
the endpoint. The upper and lower limits take their values in the extended reals.
-/

noncomputable section
open Set Filter
namespace Fujii

private lemma squareMean_eq_half_symbol {a : ℝ} (ha : 0 < a) :
    EffectiveAssembly.squareMean a = (mellinSymbol a 1 (1 / 2)).re / 2 := by
  have haxis := symbol_axis_re ha (by norm_num : (0 : ℝ) < 1 / 2) 1
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Real.rpow_one] at haxis
  rw [EffectiveAssembly.squareMean_eq_gamma_div ha, haxis]
  simp only [div_div, mul_comm a 2]

/-- The wave at the single scale `4^(-1/45)` gives a positive normalized peak. -/
theorem normalizedRaceSup_fortyFive_pos (hRH : RH4) : 0 < normalizedRaceSup 45 1 := by
  let y := Real.log SharpnessFortyFive.X
  have ha : (0 : ℝ) < 45 := by norm_num
  have hw : (mellinSymbol 45 1 (1 / 2)).re / 2 < -(zeroWave 45 1 (1 / 2) y).re := by
    simpa only [squareMean_eq_half_symbol ha, SharpnessFortyFive.oscillation_eq_neg_wave hRH]
      using SharpnessFortyFive.positive_spectral_witness hRH
  have hvalue : 0 < spectralRaceValue 45 1 y := by
    simp only [spectralRaceValue, Complex.sub_re, Complex.div_ofNat_re, Complex.neg_re]
    linarith only [hw]
  have hnorm : 0 < normalizedRaceValue 45 1 y :=
    div_pos (mul_pos (by norm_num) hvalue) (mellinSymbol_center_re_pos ha 1)
  apply hnorm.trans_le
  simpa only [phaseProfile_orbit] using
    (phaseProfile_le_peak hRH ha one_pos ⟨betaPhaseOrbit y, betaPhaseOrbit_mem_group y⟩)

/-- The critical exponent on the exponential slice, defined from the positive roots of `r_c(a) = 1`. -/
def alphaStar : ℝ := sInf {a : ℝ | 0 < a ∧ criticalOrder a = 1}

/-- The critical curve crosses order one strictly between the two certified exponents. -/
theorem alphaStar_spec (hRH : RH4) : alphaStar ∈ Ioo 10 45 ∧ criticalOrder alphaStar = 1 := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have h45 : (0 : ℝ) < 45 := by norm_num
  have hlo := (normalizedRaceSup_sign_criticalOrder hRH h10 one_pos).2.2.mp
    (normalizedRaceSup_ten_neg hRH)
  have hhi := (normalizedRaceSup_sign_criticalOrder hRH h45 one_pos).1.mp
    (normalizedRaceSup_fortyFive_pos hRH)
  have hcont : ContinuousOn criticalOrder (Icc 10 45) :=
    (continuousOn_criticalOrder hRH).mono (fun _ hx ↦ h10.trans_le hx.1)
  obtain ⟨a, ha, hroot⟩ := intermediate_value_Ioo (by norm_num : (10 : ℝ) ≤ 45) hcont
    (show (1 : ℝ) ∈ Ioo (criticalOrder 10) (criticalOrder 45) from ⟨hlo, hhi⟩)
  have hpos : 0 < a := h10.trans ha.1
  have hset : {b : ℝ | 0 < b ∧ criticalOrder b = 1} = {a} :=
    eq_singleton_iff_unique_mem.mpr ⟨⟨hpos, hroot⟩, fun _ hb ↦
      (strictMonoOn_criticalOrder hRH).injOn hb.1 hpos (hb.2.trans hroot.symm)⟩
  simpa only [alphaStar, hset, csInf_singleton] using And.intro ha hroot

theorem alphaStar_pos (hRH : RH4) : 0 < alphaStar :=
  (by norm_num : (0 : ℝ) < 10).trans (alphaStar_spec hRH).1.1

/-- Among all positive sharpness parameters, `alphaStar` is the only root. -/
theorem criticalOrder_eq_one_iff_eq_alphaStar (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    criticalOrder a = 1 ↔ a = alphaStar := by
  rw [← (alphaStar_spec hRH).2]
  exact ⟨(strictMonoOn_criticalOrder hRH).injOn ha (alphaStar_pos hRH), congrArg criticalOrder⟩

theorem existsUnique_criticalOrder_eq_one (hRH : RH4) : ∃! a : ℝ, 0 < a ∧ criticalOrder a = 1 :=
  ⟨alphaStar, ⟨alphaStar_pos hRH, (alphaStar_spec hRH).2⟩, fun _ ha ↦
    (criticalOrder_eq_one_iff_eq_alphaStar hRH ha.1).mp ha.2⟩

/-- The descending side of the exponential race includes equality at the threshold. -/
theorem expRace_tendsto_atBot_iff_le_alphaStar (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    Tendsto (expRace a) atTop atBot ↔ a ≤ alphaStar := by
  have heq : fractionalRace a 1 =ᶠ[atTop] expRace a :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hX ↦ fractionalRace_one_eq_expRace ha hX
  calc
    Tendsto (expRace a) atTop atBot ↔ Tendsto (fractionalRace a 1) atTop atBot :=
      (tendsto_congr' heq).symm
    _ ↔ criticalOrder a ≤ 1 := ((lemma_three_two hRH).2.2 a ha).2.2.2.1 1 one_pos
    _ ↔ a ≤ alphaStar := by
      rw [← (alphaStar_spec hRH).2]
      exact (strictMonoOn_criticalOrder hRH).le_iff_le ha (alphaStar_pos hRH)

theorem expRace_alphaStar_tendsto_atBot (hRH : RH4) : Tendsto (expRace alphaStar) atTop atBot :=
  (expRace_tendsto_atBot_iff_le_alphaStar hRH (alphaStar_pos hRH)).mpr le_rfl

/-- At the crossing, the next term of the expansion gives a quantitative negative upper bound. -/
theorem expRace_alphaStar_le_neg_sqrt_div_log_sq (hRH : RH4) :
    ∃ c > 0, ∀ᶠ X : ℝ in atTop, expRace alphaStar X ≤ -c * Real.sqrt X / (Real.log X)^2 := by
  obtain ⟨c, hc, hbound⟩ := ((lemma_three_two hRH).2.2 alphaStar (alphaStar_pos hRH)).2.2.2.2
  rw [(alphaStar_spec hRH).2] at hbound
  refine ⟨c, hc, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with X h hX
  exact (fractionalRace_one_eq_expRace (alphaStar_pos hRH) hX).symm.trans_le h

/-- Beyond the crossing, both leads exceed any prescribed size on every tail of scales. -/
theorem expRace_unbounded_both_of_alphaStar_lt (hRH : RH4) {a : ℝ} (ha : alphaStar < a)
    (X₀ B : ℝ) : (∃ X > X₀, B < expRace a X) ∧ (∃ X > X₀, expRace a X < -B) := by
  have hpos : 0 < a := (alphaStar_pos hRH).trans ha
  have horder : criticalOrder alphaStar < criticalOrder a :=
    strictMonoOn_criticalOrder hRH (alphaStar_pos hRH) hpos ha
  rw [(alphaStar_spec hRH).2] at horder
  obtain ⟨⟨Xp, hp, hup⟩, ⟨Xm, hm, hdown⟩⟩ :=
    ((lemma_three_two hRH).2.2 a hpos).2.2.1 1 ⟨one_pos, horder⟩ (max X₀ 0) B
  rw [fractionalRace_one_eq_expRace hpos ((le_max_right X₀ 0).trans_lt hp)] at hup
  rw [fractionalRace_one_eq_expRace hpos ((le_max_right X₀ 0).trans_lt hm)] at hdown
  exact ⟨⟨Xp, (le_max_left X₀ 0).trans_lt hp, hup⟩, ⟨Xm, (le_max_left X₀ 0).trans_lt hm, hdown⟩⟩

/-- The two extended-real limits on the oscillating side of the threshold. -/
theorem expRace_limsup_liminf_of_alphaStar_lt (hRH : RH4) {a : ℝ} (ha : alphaStar < a) :
    limsup (fun X ↦ (expRace a X : EReal)) atTop = ⊤ ∧
      liminf (fun X ↦ (expRace a X : EReal)) atTop = ⊥ := by
  constructor
  · apply (EReal.eq_top_iff_forall_lt _).2
    intro b
    have hfreq : ∃ᶠ X : ℝ in atTop, b + 1 < expRace a X :=
      frequently_atTop'.2 fun X₀ ↦ (expRace_unbounded_both_of_alphaStar_lt hRH ha X₀ (b + 1)).1
    exact (EReal.coe_lt_coe (lt_add_one b)).trans_le
      (le_limsup_of_frequently_le' (hfreq.mono fun _ h ↦ EReal.coe_le_coe h.le))
  · apply (EReal.eq_bot_iff_forall_lt _).2
    intro b
    have hfreq : ∃ᶠ X : ℝ in atTop, expRace a X < b - 1 := by
      apply frequently_atTop'.2
      intro X₀
      simpa only [neg_sub] using (expRace_unbounded_both_of_alphaStar_lt hRH ha X₀ (1 - b)).2
    exact (liminf_le_of_frequently_le' (hfreq.mono fun _ h ↦ EReal.coe_le_coe h.le)).trans_lt
      (EReal.coe_lt_coe (sub_one_lt b))

/-- The exponential race at the explicit exponent 45 has infinite upper and lower limits. -/
theorem expRace_fortyFive_limsup_liminf (hRH : RH4) :
    limsup (fun X ↦ (expRace 45 X : EReal)) atTop = ⊤ ∧
      liminf (fun X ↦ (expRace 45 X : EReal)) atTop = ⊥ :=
  expRace_limsup_liminf_of_alphaStar_lt hRH (alphaStar_spec hRH).1.2

/-- The asymptotic classification of the exponential slice of §2.1. -/
theorem exponentialThreshold_asymptotics (hRH : RH4) :
    alphaStar ∈ Ioo 10 45 ∧
      (∀ a > 0, criticalOrder a = 1 ↔ a = alphaStar) ∧
      (∀ a > 0, Tendsto (expRace a) atTop atBot ↔ a ≤ alphaStar) ∧
      (∀ a > alphaStar, limsup (fun X ↦ (expRace a X : EReal)) atTop = ⊤ ∧
        liminf (fun X ↦ (expRace a X : EReal)) atTop = ⊥) :=
  ⟨(alphaStar_spec hRH).1, fun _ ha ↦ criticalOrder_eq_one_iff_eq_alphaStar hRH ha,
    fun _ ha ↦ expRace_tendsto_atBot_iff_le_alphaStar hRH ha,
    fun _ ha ↦ expRace_limsup_liminf_of_alphaStar_lt hRH ha⟩

end Fujii
