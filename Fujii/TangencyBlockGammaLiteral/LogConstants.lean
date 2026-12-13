import Fujii.TangencyBlockGammaLiteral.Constants

/-! Kernel-checked approximations to the real logarithm of two and the principal log of `I`. -/

open Complex
namespace Fujii.Tangency.BlockGamma.Literal

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem two_test : logTest bigScale 512 (2^26) 1 (2,0) (logTwo,0) := by decide +kernel
private theorem i_test : logTest bigScale 512 (2^26) 1 (0,1) (0,logI) := by decide +kernel

theorem logTwo_error : ‖(Real.log 2:ℂ) - atScale bigScale (logTwo,0)‖ ≤ 1/(2:ℝ)^2916 := by
  have h := high_log_bound two_test
  rw [show atScale 1 (2,0) = (2:ℂ) by simp [atScale,val],
    show (2:ℂ) = ((2:ℝ):ℂ) from rfl, ← Complex.ofReal_log (by norm_num)] at h
  exact h

theorem logI_error : ‖log I - atScale bigScale (0,logI)‖ ≤ 1/(2:ℝ)^2916 := by
  have h := high_log_bound i_test
  rwa [show atScale 1 (0,1) = I by simp [atScale,val]] at h

theorem divisor_pos : 0 < divisor := by decide +kernel
theorem coefficients_length : coefficients.length ≤ 256 := by decide +kernel

end Fujii.Tangency.BlockGamma.Literal
