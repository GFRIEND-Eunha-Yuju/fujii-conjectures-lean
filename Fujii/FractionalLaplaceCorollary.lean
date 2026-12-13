import Fujii.FractionalLaplaceLowOrder
import Fujii.RaceMultiplierDiagonal

/-! The §3 complete monotonicity criterion in the notation of the all-scale threshold.
The analytic criterion identifies the preceding order as an element of the admissible
set. The previously proved upper-ray description identifies its left endpoint with `g(a)`. -/

noncomputable section
open Set

namespace Fujii

/-- The criterion with the positive-order restriction included in `admissibleOrders`. -/
theorem fractionalRace_rescaled_completelyMonotone_iff_mem_admissibleOrders {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) ↔
      r - 1 ∈ admissibleOrders a := by
  simpa only [admissibleOrders, mem_ofPred_eq, sub_pos] using
    (fractionalRace_rescaled_completelyMonotone_iff ha hr)

/-- The threshold form of the last corollary of §3, using the nonempty closed upper ray
of admissible orders. The weak inequality includes the threshold itself. -/
theorem fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_nonempty (hRH : RH4)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hn : (admissibleOrders a).Nonempty) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) ↔
      1 + allScaleOrder a ≤ r := by
  rw [fractionalRace_rescaled_completelyMonotone_iff_mem_admissibleOrders ha hr,
    admissibleOrders_eq_Ici_allScaleOrder hRH ha hn, mem_Ici, le_sub_iff_add_le,
    add_comm (allScaleOrder a) 1]

end Fujii
