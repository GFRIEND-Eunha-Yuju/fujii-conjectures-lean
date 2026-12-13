import Fujii.SpectralCoefficients
import Fujii.BetaZeroExists

/-! Small smoothing orders and zero crossings of the central spectral supremum in Lemma 3.2. -/
noncomputable section
set_option maxHeartbeats 1200000
open Filter Set
open scoped Topology
namespace Fujii

private lemma center_re_pos {a : ℝ} (ha : 0 < a) (r : ℝ) :
    0 < (mellinSymbol a r (1/2)).re := by
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    symbol_axis_re_pos ha (by norm_num : (0 : ℝ) < 1/2) r

/-- The Fourier coefficient of a single actual zero already forces a positive peak
for every order smaller than the indicated logarithmic cutoff. -/
theorem normalizedRaceSup_pos_below_zero_cutoff (hRH : RH4) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (z : StripZero)
    (hcut : r < Real.log 2 / -Real.log (gammaRatio a (1/2) z.val.im)) :
    0 < normalizedRaceSup a r := by
  let q := gammaRatio a (1/2) z.val.im
  have hq : 0 < q := gammaRatio_pos ha (by norm_num) _
  have hq' : q < 1 := gammaRatio_lt_one ha (by norm_num) (stripZero_im_ne_zero z)
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq')
  have hcut' := (lt_div_iff₀ hlog).mp hcut
  have hpow : (1/2 : ℝ) < q^r := by
    rw [Real.rpow_def_of_pos hq]
    have h := Real.exp_lt_exp.mpr (show -Real.log 2 < Real.log q * r by linarith only [hcut'])
    simpa only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div] using h
  have hm : (1 : ℝ) ≤ zeroMultiplicity z := by exact_mod_cast (zeroMultiplicity_pos z)
  by_contra! hn
  obtain ⟨u, hu, he, hmax⟩ := normalizedRaceSup_attained hRH ha hr
  have hbound := coefficient_le_one_of_nonpos hRH ha hr z (fun v ↦ (hmax v.val v.property).trans (he.le.trans hn))
  change 2 * (zeroMultiplicity z : ℝ) * q^r ≤ 1 at hbound
  have hle := mul_le_mul_of_nonneg_right hm (le_of_lt (Real.rpow_pos_of_pos hq r))
  linarith

/-- The spectral sign test gives arithmetic leads and reversals arbitrarily far out. -/
theorem fractionalRace_unbounded_both_of_normalized_pos (hRH : RH4) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hpos : 0 < normalizedRaceSup a r) (X₀ B : ℝ) :
    (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B) := by
  have hex : ∃ y, 0 < normalizedRaceValue a r y := by
    by_contra! hall
    exact hpos.not_ge (csSup_le (range_nonempty _) (by rintro _ ⟨y,rfl⟩; exact hall y))
  obtain ⟨y,hy⟩ := hex
  have hs := (lt_div_iff₀ (center_re_pos ha r)).mp hy
  exact ⟨fractionalRace_unbounded_above hRH ha hr (by linarith : 0 < spectralRaceValue a r y) X₀ B,
    fractionalRace_unbounded_below hRH ha hr X₀ (-B)⟩

/-- Orders with a strictly negative central maximum give divergence at all sufficiently large scales. -/
theorem fractionalRace_tendsto_atBot_of_normalized_neg (hRH : RH4) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hn : normalizedRaceSup a r < 0) :
    Tendsto (fractionalRace a r) atTop atBot := by
  obtain ⟨u,hu,he,hmax⟩ := normalizedRaceSup_attained hRH ha hr
  have hm := center_re_pos ha r
  apply fractionalRace_tendsto_atBot_of_uniform_neg hRH ha hr (δ := -normalizedRaceSup a r * (mellinSymbol a r (1/2)).re / 2) (half_pos (mul_pos (neg_pos.mpr hn) hm))
  intro y
  have h := (hmax (betaPhaseOrbit y) (subset_closure (mem_range_self y))).trans he.le
  rw [phaseProfile_orbit, normalizedRaceValue, div_le_iff₀ hm] at h
  linarith

/-- High orders have a negative normalized peak, uniformly bounded away from zero. -/
theorem normalizedRaceSup_largeOrder (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, normalizedRaceSup a r ≤ -(1/2) := by
  filter_upwards [spectralRaceValue_largeOrder hRH ha] with r hb
  apply csSup_le (range_nonempty _)
  rintro _ ⟨y,rfl⟩
  rw [normalizedRaceValue, div_le_iff₀ (center_re_pos ha r)]
  linarith only [hb y]

private lemma root_of_opposite_signs {f : ℝ → ℝ} {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hcont : ContinuousOn f (Icc l u)) (hlow : 0 ≤ f l) (hhigh : f u ≤ 0) :
    ∃ r > 0, f r = 0 := by
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc' hlu hcont (show 0 ∈ Icc (f u) (f l) from ⟨hhigh, hlow⟩)
  exact ⟨r, hl.trans_le hr.1, he⟩

private lemma continuousOn_order_slice {f : ℝ → ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) PositiveRaceParameters) :
    ContinuousOn (f a) (Ioi 0) := by
  have hk : Continuous (fun r : ℝ ↦ (a,r)) := continuous_const.prodMk continuous_id
  exact hf.comp hk.continuousOn (fun _ hr ↦ ⟨ha,hr⟩)

lemma continuousOn_normalizedRaceSup_order (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (normalizedRaceSup a) (Ioi 0) :=
  continuousOn_order_slice (f := normalizedRaceSup) ha (continuousOn_normalizedRaceSup hRH)

private lemma positive_peak_exists (hRH : RH4) {a : ℝ} (ha : 0 < a) (z : StripZero) :
    ∃ l > 0, 0 < normalizedRaceSup a l := by
  let q := gammaRatio a (1/2) z.val.im
  have hq : 0 < q := gammaRatio_pos ha (by norm_num) _
  have hq' : q < 1 := gammaRatio_lt_one ha (by norm_num) (stripZero_im_ne_zero z)
  let d := Real.log 2 / -Real.log q
  have hd : 0 < d := div_pos (Real.log_pos (by norm_num)) (neg_pos.mpr (Real.log_neg hq hq'))
  exact ⟨d/2, half_pos hd, normalizedRaceSup_pos_below_zero_cutoff hRH ha (half_pos hd) z (half_lt_self hd)⟩

/-- The quantitative small-order and large-order signs bracket a vanishing peak. -/
theorem exists_zero_order_of_stripZero (hRH : RH4) {a : ℝ} (ha : 0 < a) (z : StripZero) :
    ∃ r > 0, normalizedRaceSup a r = 0 := by
  obtain ⟨l, hl, hp⟩ := positive_peak_exists hRH ha z
  obtain ⟨R,hR⟩ := eventually_atTop.mp (normalizedRaceSup_largeOrder hRH ha)
  let u := max R l
  have hge : l ≤ u := le_max_right R l
  have htop : normalizedRaceSup a u ≤ 0 := (hR u (le_max_left R l)).trans (by norm_num)
  exact root_of_opposite_signs hl hge ((continuousOn_normalizedRaceSup_order hRH ha).mono
    (fun _ hr ↦ hl.trans_le hr.1)) hp.le htop

/-- Small positive real orders produce leads of arbitrary size in either direction beyond each scale. -/
theorem fractionalRace_smallOrder_unbounded_both (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    ∃ d > 0, ∀ r ∈ Ioo 0 d, ∀ X₀ B : ℝ,
      (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B) := by
  obtain ⟨z⟩ := stripZero_nonempty
  let q := gammaRatio a (1/2) z.val.im
  have hq : 0 < q := gammaRatio_pos ha (by norm_num) _
  have hq' : q < 1 := gammaRatio_lt_one ha (by norm_num) (stripZero_im_ne_zero z)
  refine ⟨Real.log 2 / -Real.log q, div_pos (Real.log_pos (by norm_num)) (neg_pos.mpr (Real.log_neg hq hq')), ?_⟩
  intro r hr X₀ B
  exact fractionalRace_unbounded_both_of_normalized_pos hRH ha hr.1
    (normalizedRaceSup_pos_below_zero_cutoff hRH ha hr.1 z hr.2) X₀ B

/-- For each positive exponent the central peak vanishes at some positive order. -/
theorem exists_zero_order (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    ∃ r > 0, normalizedRaceSup a r = 0 := by
  obtain ⟨z⟩ := stripZero_nonempty
  exact exists_zero_order_of_stripZero hRH ha z

end Fujii
