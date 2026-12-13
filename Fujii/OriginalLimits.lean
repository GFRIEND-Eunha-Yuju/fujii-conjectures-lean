import IntroProgress.Equivalences
import Fujii.IntegerTheorem

/-! # Fujii's two original limits in the variable tending to zero from above -/
open Filter Set
open scoped Topology
namespace Fujii

/-- At sharpness 45 the original conjectured limit is unconditionally false. -/
theorem original_first_limit_fails_at_45 :
    ¬ Tendsto (originalPrimeSum (fun t ↦ Real.exp (-(t ^ (45 : ℝ))))) (𝓝[>] 0) atBot := by
  change ¬ Tendsto (originalPrimeSum (expKernel 45)) (𝓝[>] 0) atBot
  intro h
  have hRH := IntroProgress.RH4_of_original_exp_limit (by norm_num : (0 : ℝ) < 45) h
  apply (alphaStar_spec hRH).1.2.not_ge
  rw [funext (originalPrimeSum_eq_race (expKernel 45))] at h
  exact (expRace_tendsto_atBot_iff_le_alphaStar hRH (by norm_num : (0 : ℝ) < 45)).mp
    (tendsto_inverseScale_iff.mp h)

/-- Fujii's second limit for every positive integer order, under the paper's RH4. -/
theorem original_second_limits (hRH : RH4) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (originalPrimeSum (integerKernel k)) (𝓝[>] 0) atBot := by
  rw [funext (originalPrimeSum_eq_race (integerKernel k))]
  exact tendsto_inverseScale_iff.mpr (theorem_two_three hRH hk).2.1

end Fujii
