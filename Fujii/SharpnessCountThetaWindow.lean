import Fujii.SharpnessCountThetaShift
import Fujii.SharpnessZeroCatalog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp

/-! Archimedean rounding at the exact top of the positive zero window. All decimal
literals denote rational numbers in `ℝ`. Both exponential comparisons use the Lean
kernel implementation of the dyadic interval tactic. -/
noncomputable section
open Complex
namespace Fujii.SharpnessZeroCount

private theorem gammaHeight_norm :
    563.5 ≤ ‖vertical (3 / 4) (1127 / 2)‖ ∧ ‖vertical (3 / 4) (1127 / 2)‖ ≤ 563.501 := by
  constructor
  · calc
      (563.5 : ℝ) = (vertical (3 / 4) (1127 / 2)).im := by rw [vertical_im]; norm_num
      _ ≤ _ := im_le_norm _
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (563.501 : ℝ))).mp
    rw [Complex.sq_norm, Complex.normSq_apply, vertical_re, vertical_im]
    norm_num

private theorem gammaHeight_log :
    let z := vertical (3 / 4) (1127 / 2)
    6.57572 < Real.log ((4 / Real.pi) * ‖z‖) ∧ Real.log ((4 / Real.pi) * ‖z‖) < 6.57574 := by
  dsimp only
  let z := vertical (3 / 4) (1127 / 2)
  obtain ⟨hl, hu⟩ := gammaHeight_norm
  change 563.5 ≤ ‖z‖ at hl
  change ‖z‖ ≤ 563.501 at hu
  have hr : 0 < 4 * ‖z‖ / Real.pi := div_pos (by linarith only [hl]) Real.pi_pos
  change 6.57572 < Real.log ((4 / Real.pi) * ‖z‖) ∧ Real.log ((4 / Real.pi) * ‖z‖) < 6.57574
  rw [div_mul_eq_mul_div, Real.lt_log_iff_exp_lt hr, Real.log_lt_iff_lt_exp hr]
  constructor
  · apply lt_trans (b := (717.465 : ℝ)) (by dyadic_interval (native := false) [prec := 32])
    rw [lt_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_lt_d6, hl]
  · apply lt_trans (b := (717.475 : ℝ)) _ (by dyadic_interval (native := false) [prec := 32])
    rw [div_lt_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d6, hu]

/-- A closed proof that the source `betaTheta` lies inside the half-integer rounding
band at 1127, with outward rational endpoints 999.97 and 1000.49 in units of π. -/
theorem betaTheta_window :
    (999.97 : ℝ) * Real.pi < SharpnessZeroCatalog.betaTheta 1127 ∧
      SharpnessZeroCatalog.betaTheta 1127 < (1000.49 : ℝ) * Real.pi := by
  let z := vertical (3 / 4) (1127 / 2)
  have hz : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 563.5) gammaHeight_norm.1
  have hr : 0 < z.re := by simp only [z, vertical_re]; norm_num
  have hang : z.arg < Real.pi / 2 := arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have he : -z.arg ≤ phaseError z ∧ phaseError z ≤ 0 :=
    phaseError_mem (by norm_num) (by norm_num) (by norm_num)
  have hl : 6.57572 < Real.log ((4 / Real.pi) * ‖z‖) ∧
      Real.log ((4 / Real.pi) * ‖z‖) < 6.57574 := gammaHeight_log
  have eqn : SharpnessZeroCatalog.betaTheta 1127 =
      (1127 / 2) * (Real.log ((4 / Real.pi) * ‖z‖) - 1) + (3 / 4) * z.arg + phaseError z := by
    rw [Real.log_mul (div_pos (by norm_num) Real.pi_pos).ne' hz.ne']
    simp only [SharpnessZeroCatalog.betaTheta, phaseError, gammaPrimitive, sub_im, mul_im,
      log_re, log_im, z, vertical_re, vertical_im]
    ring
  constructor
  · linarith only [eqn, he.1, hl.1, hang, Real.pi_lt_d6]
  · linarith only [eqn, he.2, hl.2, hang, Real.pi_gt_d6]

/-- The two strict inequalities needed by the finite β certificates. -/
theorem betaTheta_rounding_band :
    (1999 / 2 : ℝ) * Real.pi < SharpnessZeroCatalog.betaTheta 1127 ∧
      SharpnessZeroCatalog.betaTheta 1127 < (2001 / 2 : ℝ) * Real.pi := by
  obtain ⟨hl, hu⟩ := betaTheta_window
  constructor <;> linarith only [hl, hu, Real.pi_pos]

/-- Ratio form for a consumer which works in turns of size π. -/
theorem betaTheta_1127_div_pi :
    (999.97 : ℝ) < SharpnessZeroCatalog.betaTheta 1127 / Real.pi ∧
      SharpnessZeroCatalog.betaTheta 1127 / Real.pi < (1000.49 : ℝ) :=
  ⟨(lt_div_iff₀ Real.pi_pos).mpr betaTheta_window.1,
    (div_lt_iff₀ Real.pi_pos).mpr betaTheta_window.2⟩

end Fujii.SharpnessZeroCount
