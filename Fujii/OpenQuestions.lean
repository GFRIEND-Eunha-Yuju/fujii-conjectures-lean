import Fujii.ExponentialThreshold
import Fujii.AllScaleOrder

/-! # The open questions from Section 4 of *On the Fujii conjectures*

Each conjecture is a proposition. The finite-scale question uses the same
order and scale variables as the two equations in the paper.
-/
noncomputable section
namespace Fujii.OpenQuestions

/-- The Gamma equation of Conjecture 1, with multiplicities at the positive ordinates. -/
def gammaEquation (a : ℝ) : Prop :=
  4 * (∑' z : {ρ : StripZero // ρ.1.re = 1 / 2 ∧ 0 < ρ.1.im},
    (zeroMultiplicity z.1 : ℝ) * ‖Complex.Gamma (z.1.1 / (a : ℂ))‖) =
      Real.Gamma (1 / (2 * a))

/-- Section 4's first conjecture says that the positive solution set is the singleton `{α*}`. -/
def spectralSharpness : Prop := {a : ℝ | 0 < a ∧ gammaEquation a} = {alphaStar}

/-- A zero and a stationary point of the same race in the box from Section 4. -/
def tangencyInBox (z : ℝ × ℝ) : Prop :=
  0.21977173175 ≤ z.1 ∧ z.1 ≤ 0.21977173177 ∧ 0 < z.2 ∧
    |Real.log (z.2 / 3.9734443)| ≤ (10 : ℝ)⁻¹ ^ 4 ∧
    fractionalRace 1 z.1 z.2 = 0 ∧ deriv (fractionalRace 1 z.1) z.2 = 0

/-- The separately reported local interval calculation in Section 4. -/
def uniqueBoxTangency : Prop := ∃! z : ℝ × ℝ, tangencyInBox z

/-- At the tangency described in Section 4, the order should equal `g(1)`. -/
def finiteScaleThreshold : Prop := ∃ z : ℝ × ℝ, tangencyInBox z ∧ allScaleOrder 1 = z.1

/-- Section 4's final conjecture about the complete set of exponents where the curves meet. -/
def thresholdMerger : Prop := ∃ m : ℝ, 0 < m ∧
  (∀ a : ℝ, 0 < a → a < m → criticalOrder a < allScaleOrder a) ∧
  (∀ a : ℝ, m ≤ a → criticalOrder a = allScaleOrder a)

end Fujii.OpenQuestions
