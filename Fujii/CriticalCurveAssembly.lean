import Fujii.CriticalEndpoint
import Fujii.PeakComparison

/-! The critical order of the actual prime race in Lemma 3.2. The two parameter
comparisons are explicit hypotheses. Root existence, joint continuity and all three
asymptotic regimes come from the beta-zero and prime-race theorems. -/

noncomputable section
open Set Filter
open scoped Topology

namespace Fujii

/-- Infimum of the orders where the normalized peak vanishes. On the paper's
positive sharpness domain this set is a singleton under strict order comparison. -/
def criticalOrder (a : ℝ) : ℝ := sInf {r : ℝ | 0 < r ∧ normalizedRaceSup a r = 0}

section FixedSharpness
variable (hRH : RH4) {a : ℝ} (ha : 0 < a)
  (horder : StrictAntiOn (normalizedRaceSup a) (Ioi 0))

include hRH ha horder

/-- The infimum is attained at a positive zero. -/
theorem criticalOrder_spec_of_strictAnti :
    0 < criticalOrder a ∧ normalizedRaceSup a (criticalOrder a) = 0 := by
  obtain ⟨r, hr, hz⟩ := exists_zero_order hRH ha
  have hs : {t : ℝ | 0 < t ∧ normalizedRaceSup a t = 0} = {r} :=
    eq_singleton_iff_unique_mem.mpr ⟨⟨hr, hz⟩, fun t ht ↦ horder.injOn ht.1 hr (ht.2.trans hz.symm)⟩
  simpa only [criticalOrder, hs, csInf_singleton] using And.intro hr hz

theorem peak_zero_iff_eq_criticalOrder_of_strictAnti {r : ℝ} (hr : 0 < r) :
    normalizedRaceSup a r = 0 ↔ r = criticalOrder a := by
  obtain ⟨hc, hz⟩ := criticalOrder_spec_of_strictAnti hRH ha horder
  exact ⟨fun h ↦ horder.injOn hr hc (h.trans hz.symm), fun he ↦ he ▸ hz⟩

theorem peak_pos_iff_lt_criticalOrder_of_strictAnti {r : ℝ} (hr : 0 < r) :
    0 < normalizedRaceSup a r ↔ r < criticalOrder a := by
  obtain ⟨hc, hz⟩ := criticalOrder_spec_of_strictAnti hRH ha horder
  exact hz ▸ (horder.lt_iff_gt hc hr)

theorem peak_neg_iff_criticalOrder_lt_of_strictAnti {r : ℝ} (hr : 0 < r) :
    normalizedRaceSup a r < 0 ↔ criticalOrder a < r := by
  obtain ⟨hc, hz⟩ := criticalOrder_spec_of_strictAnti hRH ha horder
  exact hz ▸ (horder.lt_iff_gt hr hc)

/-- Below the critical order either lead exceeds any prescribed size arbitrarily far out. -/
theorem fractionalRace_below_criticalOrder_of_strictAnti {r : ℝ} (hr : 0 < r)
    (hlt : r < criticalOrder a) (X₀ B : ℝ) :
    (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B) :=
  fractionalRace_unbounded_both_of_normalized_pos hRH ha hr
    ((peak_pos_iff_lt_criticalOrder_of_strictAnti hRH ha horder hr).mpr hlt) X₀ B

/-- The critical order belongs to the descending side of the transition. -/
theorem fractionalRace_tendsto_atBot_iff_criticalOrder_le_of_strictAnti {r : ℝ} (hr : 0 < r) :
    Tendsto (fractionalRace a r) atTop atBot ↔ criticalOrder a ≤ r := by
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atBot.mp h 0)
    obtain ⟨X, hX, hpos⟩ := (fractionalRace_below_criticalOrder_of_strictAnti hRH ha horder hr hlt X₀ 0).1
    exact hpos.not_ge (hX₀ X hX.le)
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | he
    · exact fractionalRace_tendsto_atBot_of_normalized_neg hRH ha hr
        ((peak_neg_iff_criticalOrder_lt_of_strictAnti hRH ha horder hr).mpr hlt)
    · exact fractionalRace_tendsto_atBot_of_normalized_zero hRH ha hr
        ((peak_zero_iff_eq_criticalOrder_of_strictAnti hRH ha horder hr).mpr he.symm)

end FixedSharpness

/-- Quantitative endpoint in the paper's original scale, at any positive zero of the peak. -/
theorem fractionalRace_le_neg_sqrt_div_log_sq_of_normalized_zero (hRH : RH4) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hz : normalizedRaceSup a r = 0) :
    ∃ c > 0, ∀ᶠ X : ℝ in atTop, fractionalRace a r X ≤ -c * Real.sqrt X / (Real.log X)^2 := by
  obtain ⟨c, hc, hlog⟩ := critical_log_bound hRH ha hr hz
  refine ⟨c, hc, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually hlog, eventually_gt_atTop (1 : ℝ)] with X h hX
  have hX0 := zero_lt_one.trans hX
  have hs := Real.sqrt_pos.mpr hX0
  have hweight : Real.exp (-Real.log X / 2) = (Real.sqrt X)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX0, ← Real.exp_neg]; congr 1; ring
  change (Real.log X)^2 * Real.exp (-Real.log X / 2) * fractionalRace a r (Real.exp (Real.log X)) ≤ -c at h
  rw [Real.exp_log hX0, hweight] at h
  apply (le_div_iff₀ (pow_pos (Real.log_pos hX) 2)).mpr
  apply (div_le_iff₀ hs).mp
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

section ParameterVariation
variable (hRH : RH4)
  (horder : ∀ {a : ℝ}, 0 < a → StrictAntiOn (normalizedRaceSup a) (Ioi 0))

include hRH horder

/-- Values of the peak at fixed positive test orders retain their signs near a given
sharpness. These tests bracket its unique zero and yield continuity of the critical order. -/
theorem continuousOn_criticalOrder_of_strictAnti : ContinuousOn criticalOrder (Ioi 0) := by
  intro a ha
  have hc := (criticalOrder_spec_of_strictAnti hRH ha (horder ha)).1
  have hslice (r : ℝ) (hr : 0 < r) :
      Tendsto (fun b ↦ normalizedRaceSup b r) (𝓝[Ioi 0] a) (𝓝 (normalizedRaceSup a r)) :=
    (continuousOn_normalizedRaceSup hRH).comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ hb ↦ ⟨hb, hr⟩) a ha
  apply tendsto_order.mpr
  constructor
  · intro l hl
    by_cases hpos : 0 < l
    · have h := (peak_pos_iff_lt_criticalOrder_of_strictAnti hRH ha (horder ha) hpos).mpr hl
      filter_upwards [eventually_mem_nhdsWithin, (hslice l hpos).eventually (Ioi_mem_nhds h)] with b hb hpos'
      exact (peak_pos_iff_lt_criticalOrder_of_strictAnti hRH hb (horder hb) hpos).mp hpos'
    · filter_upwards [eventually_mem_nhdsWithin] with b hb
      exact (le_of_not_gt hpos).trans_lt (criticalOrder_spec_of_strictAnti hRH hb (horder hb)).1
  · intro u hu
    have hpos := hc.trans hu
    have h := (peak_neg_iff_criticalOrder_lt_of_strictAnti hRH ha (horder ha) hpos).mpr hu
    filter_upwards [eventually_mem_nhdsWithin, (hslice u hpos).eventually (Iio_mem_nhds h)] with b hb hneg
    exact (peak_neg_iff_criticalOrder_lt_of_strictAnti hRH hb (horder hb) hpos).mp hneg

variable (hsharp : ∀ {r : ℝ}, 0 < r → StrictMonoOn (fun a ↦ normalizedRaceSup a r) (Ioi 0))

include hsharp

theorem strictMonoOn_criticalOrder_of_comparisons : StrictMonoOn criticalOrder (Ioi 0) := by
  intro a ha b hb hab
  obtain ⟨hr, hz⟩ := criticalOrder_spec_of_strictAnti hRH ha (horder ha)
  apply (peak_pos_iff_lt_criticalOrder_of_strictAnti hRH hb (horder hb) hr).mp
  exact hz ▸ hsharp hr ha hb hab

/-- Lemma 3.2 from the two strict parameter comparisons. The same critical order occurs
in the uniqueness, oscillation, divergence and quantitative endpoint statements. -/
theorem lemma_three_two_of_comparisons :
    ContinuousOn criticalOrder (Ioi 0) ∧ StrictMonoOn criticalOrder (Ioi 0) ∧
      ∀ a > 0, (∃! r : ℝ, 0 < r ∧ normalizedRaceSup a r = 0) ∧
        (0 < criticalOrder a ∧ normalizedRaceSup a (criticalOrder a) = 0) ∧
        (∀ r ∈ Ioo 0 (criticalOrder a), ∀ X₀ B : ℝ,
          (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B)) ∧
        (∀ r > 0, Tendsto (fractionalRace a r) atTop atBot ↔ criticalOrder a ≤ r) ∧
        (∃ c > 0, ∀ᶠ X : ℝ in atTop,
          fractionalRace a (criticalOrder a) X ≤ -c * Real.sqrt X / (Real.log X)^2) := by
  refine ⟨continuousOn_criticalOrder_of_strictAnti hRH @horder,
    strictMonoOn_criticalOrder_of_comparisons hRH @horder @hsharp, ?_⟩
  intro a ha
  have h := horder ha
  obtain ⟨hr, hz⟩ := criticalOrder_spec_of_strictAnti hRH ha h
  exact ⟨⟨criticalOrder a, ⟨hr, hz⟩, fun r ⟨hr', hz'⟩ ↦ (peak_zero_iff_eq_criticalOrder_of_strictAnti hRH ha h hr').mp hz'⟩,
    ⟨hr, hz⟩, fun _ hr' ↦ fractionalRace_below_criticalOrder_of_strictAnti hRH ha h hr'.1 hr'.2,
    fun _ hr' ↦ fractionalRace_tendsto_atBot_iff_criticalOrder_le_of_strictAnti hRH ha h hr',
    fractionalRace_le_neg_sqrt_div_log_sq_of_normalized_zero hRH ha hr hz⟩

end ParameterVariation

/-- Lemma 3.2 from strict action of the two normalized Mellin multipliers on phase
series. Increasing order and decreasing sharpness give the two smoothing directions. -/
theorem lemma_three_two_of_strictMultipliers (hRH : RH4)
    (hOrder : ∀ {a s t : ℝ}, 0 < a → 0 < s → s < t → StrictPhaseUpper (peakSymbolRatio a s a t))
    (hSharp : ∀ {r a b : ℝ}, 0 < r → 0 < a → a < b → StrictPhaseUpper (peakSymbolRatio b r a r)) :
    ContinuousOn criticalOrder (Ioi 0) ∧ StrictMonoOn criticalOrder (Ioi 0) ∧
      ∀ a > 0, (∃! r : ℝ, 0 < r ∧ normalizedRaceSup a r = 0) ∧
        (0 < criticalOrder a ∧ normalizedRaceSup a (criticalOrder a) = 0) ∧
        (∀ r ∈ Ioo 0 (criticalOrder a), ∀ X₀ B : ℝ,
          (∃ X > X₀, B < fractionalRace a r X) ∧ (∃ X > X₀, fractionalRace a r X < -B)) ∧
        (∀ r > 0, Tendsto (fractionalRace a r) atTop atBot ↔ criticalOrder a ≤ r) ∧
        (∃ c > 0, ∀ᶠ X : ℝ in atTop,
          fractionalRace a (criticalOrder a) X ≤ -c * Real.sqrt X / (Real.log X)^2) :=
  lemma_three_two_of_comparisons hRH
    (fun {_} ha ↦ peak_strictAnti_order_of_strictMultiplier hRH ha (fun {_ _} hs hst ↦ hOrder ha hs hst))
    (fun {_} hr ↦ peak_strictMono_sharpness_of_strictMultiplier hRH hr (fun {_ _} ha hab ↦ hSharp hr ha hab))

end Fujii
