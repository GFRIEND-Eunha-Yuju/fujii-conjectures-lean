import Fujii.TangencyConsequences
import Fujii.TangencySignedComparisons

/-! # The reported local tangency in Section 4 -/
noncomputable section
namespace Fujii.Tangency

/-- Section 4's numerical isolation gives a unique stationary zero in the stated box. -/
theorem uniqueBoxTangency : OpenQuestions.uniqueBoxTangency :=
  uniqueBoxTangency_of_comparisons SignedHead.lineComparisons

/-- The order derivative and the second scale derivative are both negative at the certified tangency. -/
theorem derivatives_at_boxTangency {p : ℝ × ℝ} (hp : OpenQuestions.tangencyInBox p) :
    deriv (fun q ↦ fractionalRace 1 q p.2) p.1 < 0 ∧
      deriv (deriv (fractionalRace 1 p.1)) p.2 < 0 := by
  have hz := (stationaryZero_iff_paper p).mpr hp
  obtain ⟨ho,hx⟩ := derivatives_at_stationaryZero SignedHead.lineComparisons hz
  exact ⟨ho.trans (by norm_num), hx.trans (div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hz.2.1))⟩

/-- The local tangency gives only a lower bound on the paper's all-scale threshold. -/
theorem boxTangency_order_le_g_one (hRH : RH4) {p : ℝ × ℝ}
    (hp : OpenQuestions.tangencyInBox p) : p.1 ≤ allScaleOrder 1 :=
  order_le_allScaleOrder hRH SignedHead.lineComparisons ((stationaryZero_iff_paper p).mpr hp)

end Fujii.Tangency
