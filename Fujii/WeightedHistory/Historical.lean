import Fujii.WeightedHistory.Forward
import Fujii.WeightedHistory.Converse

/-! The equivalence in the introduction attributed to Fujii [3, Theorem 2]. -/
noncomputable section
open Filter
open scoped Topology
namespace Fujii.WeightedHistory

theorem historical_weighted_iff : RH4 ↔
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, if n.Prime ∧ 2 < n then
      ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * Real.log n * integerKernel 2 (x*n)
      else 0) (𝓝[>] (0 : ℝ)) atBot :=
  ⟨printed_weighted_limit_of_RH4, RH4_of_printed_weighted_limit⟩

end Fujii.WeightedHistory
