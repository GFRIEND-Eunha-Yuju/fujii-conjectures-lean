import TenProgress.TwoRows
import Fujii.FifthSpectralRows
import Fujii.FifthSpectralArithmetic
import Fujii.BetaZeroMassBound
import Fujii.SpectralContinuity

/-! Sharpness ten: sum the signed difference of the two real Hadamard rows at 1 and 29.
The archimedean contribution is shared by both rows. All zeros are counted with their
analytic multiplicities under the mod-four hypothesis; there is no finite zero catalogue. -/
noncomputable section
namespace Fujii.TenProgress

private def weight (t : ℝ) := 3.25*(1/(1/4+t^2) - 1/(812.25+t^2))
private def rowTotal := 3.25*(betaZeroMass - (1/28.5 : ℝ)*(logDeriv betaCompletion 29).re)

private lemma weight_sum (hRH : RH4) : HasSum
    (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ) * weight ρ.val.im) rowTotal := by
  have h₁ : HasSum (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ) / (1/4+ρ.val.im^2))
    betaZeroMass := (betaZeroMass_hasSum_completed hRH).summable.hasSum
  have h₂ := fifthRow_hasSum hRH (s := 29) (by norm_num)
  norm_num at h₂
  apply ((h₁.sub (h₂.mul_left (1/28.5 : ℝ))).mul_left 3.25).congr_fun
  intro ρ
  simp only [weight, fifthRow]
  ring

section
attribute [local irreducible] logDeriv DirichletCharacter.LFunction
private lemma logDeriv_at_29 : -(0.0057/(3 : ℝ)^24) < (logDeriv chi4.LFunction 29).re := by
  have h := (Complex.abs_re_le_norm _).trans_lt (beta_logDeriv_fifth_right_lt 24)
  exact (abs_lt.mp h).1
end

private lemma rowTotal_lt (hRH : RH4) : rowTotal < 3/8 := by
  have h₂ := fifth_completed_odd_re 14
  have hk : harmonic 14 = 1171733/360360 := by norm_num [harmonic,Finset.sum_range_succ]
  rw [hk] at h₂
  norm_num at h₂
  rw [rowTotal, betaZeroMass_eq_logDeriv hRH, h₂]
  linarith only [BetaMassCalc.archimedean_plus_half_lt, beta_logDeriv_one_re_lt_quarter, logDeriv_at_29]

/-- A strict all-ordinate bound on the full nonconstant amplitude. -/
theorem amplitude_ten_lt (hRH : RH4) : nonconstantAmplitude 10 1 (1/2) < 3/8 := by
  have hs := weight_sum hRH
  let a (ρ : StripZero) := (zeroMultiplicity ρ : ℝ) * gammaRatio 10 (1/2) ρ.val.im
  have hpos (ρ : StripZero) : 0 ≤ a ρ := mul_nonneg (Nat.cast_nonneg _)
    (gammaRatio_pos (by norm_num) (by norm_num) _).le
  have he (ρ : StripZero) : a ρ ≤ (zeroMultiplicity ρ : ℝ) * weight ρ.val.im :=
    mul_le_mul_of_nonneg_left (TwoRows.gammaRatio_ten_two_rows _) (Nat.cast_nonneg _)
  have h := (hs.summable.of_nonneg_of_le hpos he).tsum_le_tsum he hs.summable
  rw [hs.tsum_eq] at h
  simpa only [nonconstantAmplitude,ite_eq_right (stripZero_im_ne_zero _),Real.rpow_one,a]
    using h.trans_lt (rowTotal_lt hRH)

end Fujii.TenProgress
