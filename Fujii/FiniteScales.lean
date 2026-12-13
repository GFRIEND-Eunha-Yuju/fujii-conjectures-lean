import Fujii.MiddleUpperCore
import Fujii.CountBounds
import Fujii.MiddleLower
import Fujii.SmallScale

/-! The complete finite-scale part of Lemma 2.1. Neither the critical-line
hypothesis nor a characterization of the critical exponent is needed here. -/
noncomputable section
namespace Fujii
open FiniteRace

theorem expRace_middle_upper {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hl : 600 ≤ X) (hr : X ≤ 1000000) : expRace a X < 0 :=
  expRace_of_finite_counts ha ha' hl hr (fun _ h => delta_nonneg_to_first (by omega))
    (fun _ hl hr h₁ h₂ => delta_regular hl hr h₁ h₂) deficit_first deficit_second before_3000001

theorem expRace_finite_scales {a X : ℝ} (ha : 10 ≤ a) (ha' : a ≤ 45)
    (hX : 0 < X) (hX' : X ≤ 1000000) : expRace a X < 0 := by
  rcases le_or_gt X 29 with h | h
  · exact (expRace_small_scale ha hX h).trans (by exact mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))
  rcases le_or_gt X 600 with h' | h'
  · exact expRace_middle_lower ha ha' h.le h'
  · exact expRace_middle_upper ha ha' h'.le hX'

end Fujii
