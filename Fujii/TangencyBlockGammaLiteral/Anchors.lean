import Fujii.TangencyBlockGammaLiteral.LogConstants

/-! Certification of the 256 factorial samples defining the common interpolating polynomial. -/

open Complex Finset
namespace Fujii.Tangency.BlockGamma.Literal

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem anchor_checks : ∀ i : Fin 256, anchorTest coefficients divisor logTwo i.val := by
  intro i
  fin_cases i <;> decide +kernel

theorem common_interpolant_error {j : ℕ} (hj : j < 8193) :
    ‖(∑ i ∈ range 256, lagrangeCoeff (range 256) anchor i (vertical 2049 ((j:ℝ)/16)) *
        (Real.log ((1792+2*i).factorial:ℝ):ℂ)) -
      atScale (divisor*bigScale) (evalInt (0,j) coefficients)‖ ≤ 1/(2:ℝ)^341 := by
  apply interpolant_error coefficients_length logTwo_error _ hj
  intro i hi
  exact anchor_checks ⟨i, Finset.mem_range.mp hi⟩

end Fujii.Tangency.BlockGamma.Literal
