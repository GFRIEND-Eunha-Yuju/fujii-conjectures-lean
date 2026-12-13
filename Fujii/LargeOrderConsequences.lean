import Fujii.LargeOrder
import Fujii.SpectralConsequences

/-! The large-order range in Lemma 3.2, stated for the sum over odd primes. -/

noncomputable section
open Filter
namespace Fujii

/-- For every fixed positive sharpness, sufficiently high smoothing orders make the
prime race tend to `-∞` as the scale tends to `+∞`. The scale onset may depend on `r`. -/
theorem fractionalRace_tendsto_atBot_largeOrder (hRH : RH4) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, Tendsto (fractionalRace a r) atTop atBot := by
  filter_upwards [spectralRaceValue_largeOrder hRH ha, eventually_gt_atTop (0 : ℝ)] with r hneg hr
  have hm := symbol_axis_re_pos ha (σ := 1 / 2) (by norm_num) r
  rw [show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by norm_num] at hm
  apply fractionalRace_tendsto_atBot_of_uniform_neg hRH ha hr (div_pos hm (by norm_num : (0:ℝ) < 4))
  simpa only [neg_div] using hneg

end Fujii
