import Fujii.RaceMultiplierEndpointBounds
import Fujii.FractionalSmallScaleNeighborhood

/-! The two conclusions of Theorem 3.3 from the strict exponential tail in Lemma 2.1. -/

open Set
namespace Fujii

/-- At the crossing, the verified finite scales and the strict tail give the sign along
`criticalOrder`. Small scales and large scales are uniform in the sharpness near the crossing. -/
theorem allScaleOrder_eq_criticalOrder_near_alphaStar_of_endpoint_tail (hRH : RH4)
    (htail : ∀ X : ℝ, (10 : ℝ)^6 < X → expRace alphaStar X < 0) :
    ∃ l u : ℝ, 0 < l ∧ l < alphaStar ∧ alphaStar < u ∧
      ∀ a ∈ Ioo l u, allScaleOrder a = criticalOrder a := by
  apply allScaleOrder_eq_criticalOrder_near_of_neg hRH (alphaStar_pos hRH)
  intro X hX
  rw [(alphaStar_spec hRH).2, fractionalRace_one_eq_expRace (alphaStar_pos hRH) hX]
  rcases le_or_gt X ((10 : ℝ)^6) with hle | hgt
  · exact expRace_finite_scales (alphaStar_spec hRH).1.1.le (alphaStar_spec hRH).1.2.le
      hX (by norm_num at hle ⊢; exact hle)
  · exact htail X hgt

/-- Theorem 3.3 with the strict tail of the critical exponential race as input. -/
theorem theorem_three_three_of_endpoint_tail (hRH : RH4)
    (htail : ∀ X : ℝ, (10 : ℝ)^6 < X → expRace alphaStar X < 0) :
    (criticalOrder 1 < 1/5 ∧ 1/5 < allScaleOrder 1) ∧
      ∃ l u : ℝ, 0 < l ∧ l < alphaStar ∧ alphaStar < u ∧
        ∀ a ∈ Ioo l u, allScaleOrder a = criticalOrder a :=
  ⟨fifth_order_gap_of_endpoint_tail hRH (fun X hX ↦ (htail X hX).le),
    allScaleOrder_eq_criticalOrder_near_alphaStar_of_endpoint_tail hRH htail⟩

end Fujii
