import Fujii.FifthSpectralKernel
import Fujii.FifthSpectralRows
import Fujii.FifthSpectralArithmetic
import Fujii.BetaZeroMassBound
import Fujii.CriticalOrder

/-! The spectral inequality in Theorem 3.3. We majorize the Gamma weight by a
linear combination of five real Hadamard rows, then evaluate their weighted sums
at `1, 5, 15, 25, 29`. The positive-ordinate statement uses the conjugation
involution on actual strip zeros, with analytic multiplicity. -/
noncomputable section
open Set
namespace Fujii

/-- The signed combination of real logarithmic derivatives which exactly sums
`fifthMajorant` over the strip zeros. -/
def fifthMajorantTotal : ℝ :=
  let L (s : ℂ) := (logDeriv betaCompletion s).re
  0.904*L 1 + 3.184*L 5 - 2.548*L 15 + 2.176*L 25 - 1.091*L 29

theorem fifthMajorant_hasSum (hRH : RH4) :
    HasSum (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ) * fifthMajorant ρ.val.im)
      fifthMajorantTotal := by
  have h₁ := fifthRow_hasSum hRH (s := 1) (by norm_num)
  have h₅ := fifthRow_hasSum hRH (s := 5) (by norm_num)
  have h₁₅ := fifthRow_hasSum hRH (s := 15) (by norm_num)
  have h₂₅ := fifthRow_hasSum hRH (s := 25) (by norm_num)
  have h₂₉ := fifthRow_hasSum hRH (s := 29) (by norm_num)
  norm_num at h₁ h₅ h₁₅ h₂₅ h₂₉
  have h := ((((h₁.mul_left 0.904).add (h₅.mul_left 3.184)).sub
    (h₁₅.mul_left 2.548)).add (h₂₅.mul_left 2.176)).sub (h₂₉.mul_left 1.091)
  apply h.congr_fun
  intro ρ
  simp only [fifthMajorant]
  ring

private lemma fifth_row_eval (s : ℂ) (k : ℕ) (q : ℚ) (hz : s = 2*(k : ℂ)+1)
    (hq : harmonic k = q) : (logDeriv betaCompletion s).re =
    (Real.log (4/Real.pi) - Real.eulerMascheroniConstant + (q : ℝ))/2 +
    (logDeriv chi4.LFunction s).re := by
  rw [hz, ← hq, fifth_completed_odd_re]

section
-- Transport the norm estimate without unfolding the analytic definition of β′/β.
attribute [local irreducible] logDeriv DirichletCharacter.LFunction

private lemma fifth_beta_re (s : ℂ) (k : ℕ) (hz : s = ((5+k : ℕ) : ℂ)) :
    |(logDeriv chi4.LFunction s).re| < 0.0057/(3 : ℝ)^k := by
  subst s
  exact (Complex.abs_re_le_norm _).trans_lt (beta_logDeriv_fifth_right_lt k)

end

private lemma fifth_budget (L A d₅ d₁₅ d₂₅ d₂₉ : ℝ) (h₁ : 2*L < 83/500)
    (hA : A+1/2 < 83/500) (h₅ : d₅ < 0.0057/3^0) (h₁₅ : -(0.0057/3^10) < d₁₅)
    (h₂₅ : d₂₅ < 0.0057/3^20) (h₂₉ : -(0.0057/3^24) < d₂₉) :
    0.904*L + 3.184*((A + ((3/2 : ℚ) : ℝ))/2 + d₅)
      - 2.548*((A + ((363/140 : ℚ) : ℝ))/2 + d₁₅)
      + 2.176*((A + ((86021/27720 : ℚ) : ℝ))/2 + d₂₅)
      - 1.091*((A + ((1171733/360360 : ℚ) : ℝ))/2 + d₂₉) < 0.4935 := by
  push_cast
  linarith only [h₁,hA,h₅,h₁₅,h₂₅,h₂₉]

/-- Rational budget for the five rows, keeping the common conductor and Euler
constant together because two coefficients have negative sign. -/
theorem fifthMajorantTotal_lt (hRH : RH4) : fifthMajorantTotal < 0.4935 := by
  have hmass := betaZeroMass_lt_83_div_500 hRH
  rw [betaZeroMass, (betaZeroMass_hasSum_completed hRH).tsum_eq] at hmass
  dsimp only [fifthMajorantTotal]
  rw [fifth_row_eval 5 2 (3/2) (by norm_num) (by norm_num [harmonic,Finset.sum_range_succ]),
    fifth_row_eval 15 7 (363/140) (by norm_num) (by norm_num [harmonic,Finset.sum_range_succ]),
    fifth_row_eval 25 12 (86021/27720) (by norm_num) (by norm_num [harmonic,Finset.sum_range_succ]),
    fifth_row_eval 29 14 (1171733/360360) (by norm_num) (by norm_num [harmonic,Finset.sum_range_succ])]
  exact fifth_budget _ _ _ _ _ _ hmass BetaMassCalc.archimedean_plus_half_lt
    (abs_lt.mp (fifth_beta_re 5 0 (by norm_num))).2 (abs_lt.mp (fifth_beta_re 15 10 (by norm_num))).1
    (abs_lt.mp (fifth_beta_re 25 20 (by norm_num))).2 (abs_lt.mp (fifth_beta_re 29 24 (by norm_num))).1

private lemma fifth_weight_le (ρ : StripZero) :
    (zeroMultiplicity ρ : ℝ) * (Real.cosh (Real.pi*ρ.val.im)) ^ (-(1/10 : ℝ)) ≤
      (zeroMultiplicity ρ : ℝ) * fifthMajorant ρ.val.im := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := (cosh_fifth_le_exp ρ.val.im).trans (fifth_exp_le_majorant (abs_nonneg ρ.val.im))
  simpa only [fifthMajorant,fifthRow,sq_abs] using h

/-- Absolute convergence of the full (two-sided) series bounded in Theorem 3.3. -/
theorem fifth_cosh_zero_summable (hRH : RH4) : Summable (fun ρ : StripZero ↦
    (zeroMultiplicity ρ : ℝ) * (Real.cosh (Real.pi*ρ.val.im)) ^ (-(1/10 : ℝ))) :=
  (fifthMajorant_hasSum hRH).summable.of_nonneg_of_le
    (fun ρ ↦ mul_nonneg (Nat.cast_nonneg (zeroMultiplicity ρ)) (Real.rpow_nonneg (Real.cosh_pos _).le _)) fifth_weight_le

/-- Uniform strictly subunit mass for both signs of the ordinate. -/
theorem fifth_zero_sum_lt (hRH : RH4) :
    2 * (∑' ρ : StripZero, (zeroMultiplicity ρ : ℝ) *
      (Real.cosh (Real.pi*ρ.val.im)) ^ (-(1/10 : ℝ))) < 0.987 := by
  have h := (fifth_cosh_zero_summable hRH).tsum_le_tsum fifth_weight_le (fifthMajorant_hasSum hRH).summable
  rw [(fifthMajorant_hasSum hRH).tsum_eq] at h
  linarith only [h,fifthMajorantTotal_lt hRH]

/-- The paper's `4 ∑_{γ>0} m(γ) (cosh πγ)⁻¹ᐟ¹⁰ < 0.987`, indexed by actual zeros. -/
theorem fifth_positive_zero_sum_lt (hRH : RH4) :
    4 * (∑' ρ : {z : StripZero // 0 < z.val.im}, (zeroMultiplicity ρ.val : ℝ) *
      (Real.cosh (Real.pi*ρ.val.val.im)) ^ (-(1/10 : ℝ))) < 0.987 := by
  classical
  let f (z : StripZero) := (zeroMultiplicity z : ℝ) *
    (Real.cosh (Real.pi*z.val.im)) ^ (-(1/10 : ℝ))
  let S : Set StripZero := {z | 0 < z.val.im}
  let p := S.indicator f
  let e := reflectedBetaZero_involutive.toPerm reflectedBetaZero
  have hf : Summable f := fifth_cosh_zero_summable hRH
  have hp : Summable p := hf.indicator _
  have hpair (z : StripZero) : p z + p (e z) = f z := by
    have hz : z.val.im ≠ 0 := stripZero_im_ne_zero z
    have hval : f (e z) = f z := by
      change f (reflectedBetaZero z) = f z
      simp only [f,zeroMultiplicity_reflected,reflectedBetaZero_val,Complex.conj_im,mul_neg,Real.cosh_neg]
    have hz' : (e z).val.im = -z.val.im := rfl
    simp only [p,Set.indicator_apply,S,mem_ofPred_eq,hval,hz']
    rcases lt_or_gt_of_ne hz with h | h <;> simp [h,not_lt.mpr h.le]
  have hsub : (∑' z : S, f z.val) = ∑' z, p z := tsum_subtype S f
  have hsum : (∑' z, p z) + (∑' z, p z) = ∑' z, f z := by
    conv_lhs => rhs; rw [← e.tsum_eq p]
    have hpe : Summable (fun z ↦ p (e z)) := hp.comp_injective e.injective
    exact (hp.tsum_add hpe).symm.trans (tsum_congr hpair)
  change 4 * (∑' z : S, f z.val) < 0.987
  rw [hsub]
  have h : 2 * (∑' z, f z) < 0.987 := fifth_zero_sum_lt hRH
  linarith only [hsum,h]

/-- The full spectral mass controls the supremum with a uniform strict gap. -/
theorem normalizedRaceSup_fifth_lt (hRH : RH4) : normalizedRaceSup 1 (1/5) < -0.013 := by
  let A := nonconstantAmplitude 1 (1/5) (1/2)
  have hmass : 2*A < 0.987 := by
    simpa only [A,nonconstantAmplitude,ite_eq_right (stripZero_im_ne_zero _),gammaRatio_fifth_eq_cosh]
      using fifth_zero_sum_lt hRH
  have hpeak : normalizedRaceSup 1 (1/5) ≤ 2*A-1 := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    have hp := symbol_axis_re_pos (a := 1) (σ := 1/2) one_pos (by norm_num) (1/5)
    have hw := neg_zeroWave_re_le_amplitude hRH (a := 1) (σ := 1/2) (r := 1/5)
      one_pos (by norm_num) (by norm_num) y
    simp only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at hp hw
    simp only [normalizedRaceValue,spectralRaceValue,Complex.sub_re,Complex.div_ofNat_re,Complex.neg_re]
    apply (div_le_iff₀ hp).mpr
    dsimp only [A]
    linarith only [hw]
  linarith only [hmass,hpeak]

/-- The first strict inequality of Theorem 3.3, under the conductor-four RH. -/
theorem criticalOrder_one_lt_one_fifth (hRH : RH4) : criticalOrder 1 < 1/5 :=
  (peak_neg_iff_criticalOrder_lt_of_strictAnti hRH one_pos (peak_strictAnti_order hRH one_pos)
    (by norm_num : 0 < (1/5 : ℝ))).mp ((normalizedRaceSup_fifth_lt hRH).trans (by norm_num))

/-- At order `1/5` the original prime race tends to minus infinity as `X → +∞`. -/
theorem fractionalRace_one_fifth_tendsto_atBot (hRH : RH4) :
    Filter.Tendsto (fractionalRace 1 (1/5)) Filter.atTop Filter.atBot :=
  fractionalRace_tendsto_atBot_of_normalized_neg hRH one_pos (by norm_num : 0 < (1/5 : ℝ))
    ((normalizedRaceSup_fifth_lt hRH).trans (by norm_num))

end Fujii
