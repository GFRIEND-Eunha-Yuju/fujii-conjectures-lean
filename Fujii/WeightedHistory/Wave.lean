import Fujii.SharpnessTenEuler
import Fujii.BetaZeroMassBound

/-! One Euler factor at sharpness one suffices for the square of the Gamma ratio.
There is a factor `1/4`, in addition to the strict zero-mass bound. -/
noncomputable section
open Complex Finset
namespace Fujii.WeightedHistory

def center : ℝ := (mellinSymbol 1 2 (1/2)).re
lemma center_pos : 0 < center := by
  simpa only [center, ofReal_div, ofReal_one, ofReal_ofNat] using
    symbol_axis_re_pos (a:=1) (σ:=1/2) one_pos (by norm_num) 2

lemma ratio_sq_le (t : ℝ) : (gammaRatio 1 (1/2) t)^2 ≤ (1/4) / (1/4 + t^2) := by
  have h := gamma_ratio_sq_mul_euler_factors_le_one (z:=vertical (1/2) t) (by rw [vertical_re]; norm_num) 1
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero, vertical_re, vertical_im] at h
  have hr : gammaRatio 1 (1/2) t = ‖Gamma (vertical (1/2) t)‖ / Real.Gamma (1/2) := by simp [gammaRatio]
  rw [hr]; apply (le_div_iff₀ (by positivity)).mpr; nlinarith only [h]

lemma amplitude_le (hRH : RH4) : nonconstantAmplitude 1 2 (1/2) ≤ (1/4)*betaZeroMass := by
  let w (z : StripZero) := (zeroMultiplicity z : ℝ) / (1/4 + z.val.im^2)
  let a (z : StripZero) := if z.val.im = 0 then 0 else (zeroMultiplicity z : ℝ) * (gammaRatio 1 (1/2) z.val.im)^(2:ℝ)
  have hs : Summable (fun z ↦ (1/4:ℝ) * w z) := (betaZeroMass_hasSum_completed hRH).summable.mul_left _
  have h₀ (z : StripZero) : 0 ≤ a z := by
    dsimp only [a]; split_ifs
    · exact le_rfl
    · rw [Real.rpow_two]; positivity
  have h (z : StripZero) : a z ≤ (1/4) * w z := by
    dsimp only [a,w]; split_ifs
    · positivity
    · rw [Real.rpow_two]; exact (mul_le_mul_of_nonneg_left (ratio_sq_le _) (Nat.cast_nonneg _)).trans_eq (by ring)
  change (∑' z, a z) ≤ (1/4) * ∑' z, w z
  rw [← tsum_mul_left]; exact (hs.of_nonneg_of_le h₀ h).tsum_le_tsum h hs

/-- The wave cannot consume as much as one twentieth of the central Mellin value. -/
theorem wave_bound (hRH : RH4) (y : ℝ) : -(zeroWave 1 2 (1/2) y).re ≤ center * (83/2000) := by
  have hw := neg_zeroWave_re_le_amplitude (a:=1) (σ:=1/2) (r:=2) hRH one_pos (by norm_num) (by norm_num) y
  simp only [ofReal_div,ofReal_one,ofReal_ofNat] at hw
  have h := amplitude_le hRH
  exact hw.trans (mul_le_mul_of_nonneg_left (by linarith only [h,betaZeroMass_lt_83_div_500 hRH]) center_pos.le)

end Fujii.WeightedHistory
