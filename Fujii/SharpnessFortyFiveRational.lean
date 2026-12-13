import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Finite lower certificate for the second integral in Section 2. -/

open Finset
namespace Fujii.SharpnessFortyFive

/-- The contribution with log-series index `k+1` and exponential index `j`.
The factorial in the exponential series cancels the factorial in the beta integral. -/
def betaTerm (k j : ℕ) : ℚ :=
  4 ^ j / ((k + 1 : ℚ) * ∏ i ∈ range (j+1), (1 + 2 * (k+1 : ℚ) / 45 + i))

/-- Ten exponential terms and seventy-two logarithm terms. -/
def betaCertificate : ℚ :=
  (2/55) * ∑ k ∈ range 72, ∑ j ∈ range 10, betaTerm k j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma betaCertificate_gt : 1293 / 1000 < betaCertificate := by decide +kernel

end Fujii.SharpnessFortyFive
