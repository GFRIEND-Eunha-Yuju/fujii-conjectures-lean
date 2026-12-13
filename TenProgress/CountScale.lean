import TenProgress.PrimeBounds
import Fujii.DusartBound

/-! A reduced ordinary-prime minorant sufficient for the sharpness-ten race. The large
arguments use an elementary Chebyshev bound. The small ones use finite counting only. -/
noncomputable section
open Real
namespace Fujii.TenProgress
open EffectiveSquares

/-- The real cutoff is inclusive; the elementary prime counting estimate is unconditional. -/
theorem reduced_count_large {t : ℝ} (ht : (2:ℝ)^16 ≤ t) :
    0.84 * dusartMinorant t ≤ primeCount t := by
  have ht' : (65536:ℝ) ≤ t := by norm_num at ht; exact ht
  have hp : 0 < t := by linarith
  have hy₀ := log_le_log (by norm_num : (0:ℝ) < 2^16) ht
  rw [log_pow] at hy₀
  have hy : 11 ≤ log t := by norm_num at hy₀; linarith only [hy₀,log_two_gt_d9]
  have h2048 : log (2048:ℝ) ≤ 11 := by
    rw [show (2048:ℝ)=2^11 by norm_num, log_pow]; norm_num; linarith only [log_two_lt_d9]
  have hsmall := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ)<2048))
  rw [log_div hp.ne' (by norm_num)] at hsmall
  have hy' : log t ≤ t/1024 := by linarith only [ht',h2048,hsmall]
  have hly : 0 < log t := by linarith
  have hquot : t / log t ≤ t/11 := div_le_div_of_nonneg_left hp.le (by norm_num) hy
  have hpr := PrimeBounds.prime_count_lower (x:=t) (by linarith)
  apply le_trans _ hpr
  rw [dusartMinorant, le_div_iff₀ hly]
  calc 0.84*(t/log t + t/(log t)^2)*log t = 0.84*(t + t/log t) := by field_simp
       _ ≤ _ := by linarith only [hquot, hy', hp]

/-- On the full domain of the square-window comparison: no Dusart or ordinary-zeta RH. -/
theorem reduced_count {t : ℝ} (ht : 599 ≤ t) : 0.84 * dusartMinorant t ≤ primeCount t := by
  rcases le_or_gt ((2:ℝ)^16) t with h | h
  · exact reduced_count_large h
  · have hp : 0 ≤ dusartMinorant t := by
      have ht' : 0 < t := by linarith
      have hy : 0 < log t := log_pos (by linarith)
      unfold dusartMinorant; positivity
    have hb := DusartBound.dusartMinorant_le_primeCount_verified ht
      (h.le.trans (by norm_num : (2:ℝ)^16 ≤ 131671))
    linarith only [hp, hb]

end Fujii.TenProgress
