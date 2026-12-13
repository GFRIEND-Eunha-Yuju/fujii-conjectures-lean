import Fujii.FractionalLaplaceCorollary
import Fujii.RaceMultiplierWitness

/-! The §3 complete monotonicity threshold from one admissible pair. -/

noncomputable section
namespace Fujii

/-- Complete monotonicity supplies its own admissible witness at order `r - 1`.
Taking the infimum gives the necessary threshold bound for all positive parameters. -/
theorem one_add_allScaleOrder_le_of_rescaled_completelyMonotone {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hcm : CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a)))) :
    1 + allScaleOrder a ≤ r := by
  have hmem := (fractionalRace_rescaled_completelyMonotone_iff_mem_admissibleOrders ha hr).mp hcm
  simpa only [add_comm (allScaleOrder a) 1] using
    (le_sub_iff_add_le.mp (allScaleOrder_le_of_admissible hmem))

/-- A single admissible pair `(a₀,q₀)` supplies the threshold criterion at every positive
sharpness. Its transported witness at `a` is `q₀ * max 1 (a / a₀)`. -/
theorem fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_admissible_pair
    (hRH : RH4) {a₀ q₀ a r : ℝ} (ha₀ : 0 < a₀) (hq₀ : q₀ ∈ admissibleOrders a₀)
    (ha : 0 < a) (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a r (z ^ (-1 / a))) ↔
      1 + allScaleOrder a ≤ r :=
  fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder_of_nonempty hRH ha hr
    ⟨_, order_mul_max_ratio_mem_admissibleOrders ha₀ hq₀ ha⟩

end Fujii
