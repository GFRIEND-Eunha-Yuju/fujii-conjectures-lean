import Fujii.SharpnessTenEuler
import Fujii.BetaZeroMassIdentity
import Fujii.SpectralContinuity

/-! At order one, compare every coefficient of the real profile at sharpness ten
with the absolutely summable Lorentzian mass of the actual critical-line zeros. -/
noncomputable section
open Set
namespace Fujii

theorem nonconstantAmplitude_ten_le (hRH : RH4) :
    nonconstantAmplitude 10 1 (1/2) ≤ 3 * betaZeroMass := by
  let w (z : StripZero) := (zeroMultiplicity z : ℝ) / (1/4 + z.val.im^2)
  let a (z : StripZero) := if z.val.im = 0 then 0 else
    (zeroMultiplicity z : ℝ) * (gammaRatio 10 (1/2) z.val.im) ^ (1:ℝ)
  have hs : Summable (fun z ↦ 3 * w z) := (betaZeroMass_hasSum_completed hRH).summable.mul_left _
  have hpos (z : StripZero) : 0 ≤ a z := by
    simp only [a,Real.rpow_one]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (gammaRatio_pos (by norm_num) (by norm_num) _).le
  have he (z : StripZero) : a z ≤ 3 * w z := by
    simp only [a,w,Real.rpow_one]; split_ifs
    · positivity
    · calc
        _ ≤ (zeroMultiplicity z : ℝ) * (3 / (1/4 + z.val.im^2)) :=
          mul_le_mul_of_nonneg_left (gammaRatio_ten_le _) (Nat.cast_nonneg _)
        _ = _ := by ring
  change (∑' z, a z) ≤ 3 * ∑' z, w z
  rw [← tsum_mul_left]
  exact (hs.of_nonneg_of_le hpos he).tsum_le_tsum he hs

/-- Uniform estimate for the supremum over *all* real log-scales. -/
theorem normalizedRaceSup_ten_le (hRH : RH4) : normalizedRaceSup 10 1 ≤ 6 * betaZeroMass - 1 := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨y,rfl⟩
  have hp := symbol_axis_re_pos (a:=10) (σ:=1/2) (by norm_num) (by norm_num) 1
  have hw := neg_zeroWave_re_le_amplitude hRH (a:=10) (σ:=1/2) (r:=1)
    (by norm_num) (by norm_num) one_pos y
  have hm := mul_le_mul_of_nonneg_left (nonconstantAmplitude_ten_le hRH) hp.le
  simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hp hw hm
  simp only [normalizedRaceValue,spectralRaceValue,Complex.sub_re,Complex.div_ofNat_re,Complex.neg_re]
  apply (div_le_iff₀ hp).mpr
  linarith only [hw,hm]

end Fujii
