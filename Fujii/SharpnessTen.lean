import Fujii.BetaZeroMassBound
import Fujii.SharpnessTenComparison

/-! The sharpness-ten sign from Section 2 for the normalized order-one race. -/
namespace Fujii

/-- A uniform, strictly negative margin over all real log-scales at `a = 10`, `r = 1`. -/
theorem normalizedRaceSup_ten_lt_neg_one_div_250 (hRH : RH4) :
    normalizedRaceSup 10 1 < -(1/250 : ℝ) := by
  linarith only [normalizedRaceSup_ten_le hRH, betaZeroMass_lt_83_div_500 hRH]

/-- The Section 2 lower comparison for critical sharpness. -/
theorem normalizedRaceSup_ten_neg (hRH : RH4) : normalizedRaceSup 10 1 < 0 :=
  (normalizedRaceSup_ten_lt_neg_one_div_250 hRH).trans (by norm_num)

end Fujii
