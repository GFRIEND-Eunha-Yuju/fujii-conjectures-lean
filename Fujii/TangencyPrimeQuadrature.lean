import Fujii.TangencyCertificate
import Fujii.TangencyGammaMajorants
import Fujii.TangencyQuadratureIntegral

/-! # Uniform prime-cutoff error of the tangency quadrature -/

noncomputable section
open MeasureTheory
namespace Fujii.Tangency.Quadrature

private theorem continuous_weight (w : MeshShift.Weight) {d : ℝ} (hd : 0 < d) :
    Continuous (fun t : ℝ ↦ w.eval (vertical d t)) := by
  have hv : Continuous (vertical d) := by unfold vertical; fun_prop
  cases w with
  | one => exact continuous_const
  | linear => exact hv
  | quadratic => exact hv.pow 2
  | logGamma => exact continuousOn_logGamma.comp_continuous hv (fun t ↦ by simpa [rightHalfPlane] using hd)

/-- Both prime integrals can be shifted before subtracting. The tail estimate on
real part 16 applies to all four analytic weights and the whole closed parameter box. -/
theorem prime_cutoff_error (w : MeshShift.Weight) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    ‖line 3 r y (fun t ↦ w.eval (vertical 3 t)) - MeshShift.truncatedLine w 3 r y Certificate.primes‖ ≤
      (4 : ℝ)^16 / (15 * 512^15) * 20000 * moment 17 0 := by
  have hrpos : 0 < r := (show 0 < orderLo by norm_num [orderLo]).trans_le hr.1
  rw [MeshShift.fullLine_shift (e := 16) w (by norm_num) (by norm_num) hrpos y,
    MeshShift.truncatedLine_shift (e := 16) w (by norm_num) (by norm_num) hrpos y]
  have hfull : Integrable (term 16 r y (fun t ↦ w.eval (vertical 16 t))) := by
    apply term_integrable (by norm_num) hrpos y (continuous_weight w (by norm_num))
      (B := 17^2) (by norm_num)
    intro t
    apply (w.norm_eval_vertical_le (by norm_num) t).trans
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [abs_nonneg t]
  have htrunc := MeshShift.truncatedTerm_integrable w (d := 16) (by norm_num) hrpos y Certificate.primes
  rw [line, MeshShift.truncatedLine, ← smul_sub, ← integral_sub hfull htrunc]
  exact norm_normalized_integral_le_moment (by positivity) (fun t ↦ norm_term_sub_truncated_integrand_le_density w hr hy t)

end Fujii.Tangency.Quadrature
