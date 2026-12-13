import Fujii.DusartRange
import Fujii.EffectiveCriticalBound
import Fujii.EffectiveContour
import Fujii.ExponentialEndpointAssembly

noncomputable section
namespace Fujii.PrimeRouteReview
open Real Set DusartBound EffectiveAssembly

/-- Exact closed scale endpoint of the frozen pointwise certificate, with the original window. -/
def certifiedCap : ℝ := (2097751 : ℝ) ^ (32 / 17 : ℝ)

theorem squareLowerAt_certifiedCap {a X : ℝ} (ha : 10 ≤ a) (hx : (10 : ℝ)^6 ≤ X)
    (hu : X ≤ certifiedCap) : SquareLowerAt a X := by
  have hp : 0 < X := lt_of_lt_of_le (by norm_num) hx
  have hh := log_le_log hp hu
  rw [certifiedCap, log_rpow (by norm_num : (0 : ℝ) < 2097751)] at hh
  apply squareLowerAt_of_window ha hx
  intro t hlo hhi
  apply dusartMinorant_le_primeCount_up_to_2097751
  · exact (LargeScaleArithmetic.square_cutoff_gt_599 (log_le_log (by norm_num) hx)).le.trans hlo
  · exact hhi.trans ((exp_le_exp.mpr (show 17 * log X / 32 ≤ log 2097751 by linarith)).trans
      (exp_log (by norm_num : (0 : ℝ) < 2097751)).le)

theorem scale_gain : (2 : ℝ)^(79 / 2 : ℝ) < certifiedCap := by
  apply (log_lt_log_iff (rpow_pos_of_pos (by norm_num) _) (rpow_pos_of_pos (by norm_num) _)).mp
  rw [log_rpow (by norm_num : (0 : ℝ) < 2), log_rpow (by norm_num : (0 : ℝ) < 2097751)]
  have hh := log_lt_log (by norm_num : (0 : ℝ) < 2^21) (by norm_num : (2 : ℝ)^21 < 2097751)
  rw [log_pow] at hh
  norm_num at hh
  linarith [log_pos (by norm_num : (1:ℝ) < 2)]

/-- Only the nonprincipal character RH is used for the Mangoldt/spectral side. -/
theorem criticalMangoldt (h : RH4) {X : ℝ} (hx : 1 < X) : MangoldtUpperAt alphaStar X := by
  have ha := (alphaStar_spec h).1
  exact EffectiveMangoldt.mangoldtUpperAt_of_shift h ha.1.le ha.2.le hx
    (EffectiveMangoldt.effectiveContour_shift h ha.1.le ha.2.le (log_pos hx).le)

theorem margin_certifiedCap (h : RH4) {X : ℝ} (hx : (10 : ℝ)^6 ≤ X) (hu : X ≤ certifiedCap) :
    expRace alphaStar X < -0.8 * sqrt X / (log X)^2 :=
  expRace_large_of_inputs (alphaStar_spec h).1.1.le hx
    (criticalMangoldt h (lt_of_lt_of_le (by norm_num) hx))
    (squareLowerAt_certifiedCap (alphaStar_spec h).1.1.le hx hu) (alphaStar_isLUB_oscillation h)

end Fujii.PrimeRouteReview
