import Fujii.FractionalLaplaceThreshold
import Fujii.RaceMultiplierEndpointBounds

/-! Complete monotonicity from the sign of the exponential race at the spectral crossing. -/

namespace Fujii

/-- At the spectral crossing the verified finite scales include `10^6`. The weak sign
on the open tail supplies a witness at every positive sharpness. -/
theorem fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_endpoint_tail
    (hRH : RH4) (htail : ∀ X : ℝ, (10 : ℝ)^6 < X → expRace alphaStar X ≤ 0)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) ↔
      1 + allScaleOrder a ≤ r :=
  fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_nonempty hRH ha hr
    (admissibleOrders_nonempty_of_endpoint_tail hRH htail ha)

/-- At `alphaStar`, the first completely monotone order is exactly two. -/
theorem fractionalRace_rescaled_alphaStar_completelyMonotone_iff_of_endpoint_tail
    (hRH : RH4) (htail : ∀ X : ℝ, (10 : ℝ)^6 < X → expRace alphaStar X ≤ 0)
    {r : ℝ} (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace alphaStar r (z ^ (-1 / alphaStar))) ↔
      2 ≤ r := by
  rw [fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_endpoint_tail hRH htail
    (alphaStar_pos hRH) hr, allScaleOrder_alphaStar_eq_one_of_endpoint_tail hRH htail, one_add_one_eq_two]

end Fujii
