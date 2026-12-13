import Fujii.RaceMultiplierWitness
import Fujii.ExponentialThreshold
import Fujii.FiniteScales
import Fujii.FifthSpectral

/-! # All-scale orders from the exponential endpoint

The verified finite-scale race covers its right endpoint `10^6`. Nonpositivity above
that scale supplies an order-one witness. At `alphaStar` this gives an explicit
admissible order at every positive sharpness and the strict separation in Theorem 3.3.
-/

open Set
namespace Fujii

/-- Throughout the certified sharpness interval, order one is admissible exactly when
its exponential race stays nonpositive above the finite-scale cutoff. -/
theorem one_mem_admissibleOrders_iff_tail_nonpos {a : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45) :
    1 ∈ admissibleOrders a ↔ ∀ X : ℝ, (10 : ℝ)^6 < X → expRace a X ≤ 0 := by
  have hpos : 0 < a := lt_of_lt_of_le (by norm_num) ha
  constructor
  · intro hr X hX
    have hXpos : 0 < X := lt_trans (by norm_num) hX
    rw [← fractionalRace_one_eq_expRace hpos hXpos]
    exact hr.2 X hXpos
  · intro htail
    refine ⟨one_pos, fun X hX ↦ ?_⟩
    rw [fractionalRace_one_eq_expRace hpos hX]
    rcases le_or_gt X ((10 : ℝ)^6) with hle | hgt
    · exact (expRace_finite_scales ha ha' hX (by norm_num at hle ⊢; exact hle)).le
    · exact htail X hgt

/-- The strict separation uses a positive finite-scale witness and a single admissible
pair at any positive sharpness. -/
theorem fifth_order_gap_of_admissible_pair (hRH : RH4) {a₀ r₀ : ℝ}
    (ha₀ : 0 < a₀) (hr₀ : r₀ ∈ admissibleOrders a₀) :
    criticalOrder 1 < 1/5 ∧ 1/5 < allScaleOrder 1 := by
  exact ⟨criticalOrder_one_lt_one_fifth hRH,
    lt_allScaleOrder_of_positive_race_of_admissible_pair hRH ha₀ hr₀ one_pos
      (X := 4) (by norm_num) ((by norm_num : (0 : ℝ) < 103/1000).trans
        FifthOrder.fractionalRace_one_fifth_four_gt)⟩

section EndpointTail

variable (hRH : RH4) (htail : ∀ X : ℝ, (10 : ℝ)^6 < X → expRace alphaStar X ≤ 0)
include hRH htail

/-- The endpoint tail completes the order-one witness at the spectral crossing. -/
theorem one_mem_admissibleOrders_alphaStar_of_tail_nonpos : 1 ∈ admissibleOrders alphaStar :=
  (one_mem_admissibleOrders_iff_tail_nonpos (alphaStar_spec hRH).1.1.le
    (alphaStar_spec hRH).1.2.le).2 htail

/-- An explicit order in the admissible set at every positive sharpness. -/
theorem max_ratio_mem_admissibleOrders_of_endpoint_tail {a : ℝ} (ha : 0 < a) :
    max 1 (a / alphaStar) ∈ admissibleOrders a := by
  simpa only [one_mul] using order_mul_max_ratio_mem_admissibleOrders (alphaStar_pos hRH)
    (one_mem_admissibleOrders_alphaStar_of_tail_nonpos hRH htail) ha

theorem admissibleOrders_nonempty_of_endpoint_tail {a : ℝ} (ha : 0 < a) :
    (admissibleOrders a).Nonempty := ⟨_, max_ratio_mem_admissibleOrders_of_endpoint_tail hRH htail ha⟩

/-- The full upper ray, including its attained left endpoint. -/
theorem admissibleOrders_eq_Ici_of_endpoint_tail {a : ℝ} (ha : 0 < a) :
    admissibleOrders a = Ici (allScaleOrder a) :=
  admissibleOrders_eq_Ici_allScaleOrder hRH ha (admissibleOrders_nonempty_of_endpoint_tail hRH htail ha)

/-- The critical lower bound and the upper bound supplied by the multiplier. -/
theorem allScaleOrder_bounds_of_endpoint_tail {a : ℝ} (ha : 0 < a) :
    0 < criticalOrder a ∧ criticalOrder a ≤ allScaleOrder a ∧
      allScaleOrder a ≤ max 1 (a / alphaStar) := by
  simpa only [one_mul] using allScaleOrder_bounds_of_admissible_pair hRH (alphaStar_pos hRH)
    (one_mem_admissibleOrders_alphaStar_of_tail_nonpos hRH htail) ha

theorem allScaleOrder_alphaStar_eq_one_of_endpoint_tail : allScaleOrder alphaStar = 1 := by
  have hmem := one_mem_admissibleOrders_alphaStar_of_tail_nonpos hRH htail
  apply le_antisymm (allScaleOrder_le_of_admissible hmem)
  exact (alphaStar_spec hRH).2 ▸ criticalOrder_le_allScaleOrder hRH (alphaStar_pos hRH) ⟨1, hmem⟩

/-- The two strict inequalities of Theorem 3.3 from the weak exponential tail. -/
theorem fifth_order_gap_of_endpoint_tail : criticalOrder 1 < 1/5 ∧ 1/5 < allScaleOrder 1 :=
  fifth_order_gap_of_admissible_pair hRH (alphaStar_pos hRH)
    (one_mem_admissibleOrders_alphaStar_of_tail_nonpos hRH htail)

end EndpointTail
end Fujii
