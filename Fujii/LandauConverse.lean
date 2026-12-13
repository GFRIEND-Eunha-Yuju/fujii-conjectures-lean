import Fujii.LandauConverseMellin
import Fujii.LandauConverseContinuation
import Fujii.BetaZeroMassIdentity
import Fujii.ExponentialThreshold

/-! # The Hardy–Littlewood–Landau converse and Fujii's counterexample

An eventual upper bound on the exponential prime race at exponent one yields a
positive Mellin measure. Its transform excludes beta zeros to the right of the
critical line. The functional equation then puts every open-strip zero on the line.
Stable transfer and the conditional oscillation at exponent 45 close the
contradiction in the paragraph following Theorem 2.2.
-/

open Filter
open scoped Topology
namespace Fujii

/-- The one-sided Hardy–Littlewood–Landau converse for the actual prime race. -/
theorem RH4_of_expRace_one_eventually_le {M : ℝ}
    (hM : ∀ᶠ X in atTop, expRace 1 X ≤ M) : RH4 := by
  obtain ⟨C, μ, hμ⟩ := Landau.exists_race_mellin_measure hM
  have hright := Landau.beta_ne_zero_of_mellin_measure hμ
  intro s hs₀ hs₁ hz
  refine le_antisymm (le_of_not_gt fun h ↦ hright s h hz) (le_of_not_gt ?_)
  intro hleft
  have hcompleted : betaCompletion s = 0 :=
    (betaCompletion_zero_iff s).2 ⟨⟨s, hs₀, hs₁, hz⟩, rfl⟩
  have hreflected : betaCompletion (1 - s) = 0 := by
    rw [betaCompletion_reflect, hcompleted, mul_zero]
  obtain ⟨ρ, hρ⟩ := (betaCompletion_zero_iff (1 - s)).1 hreflected
  have hre : 1 / 2 < (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  apply hright (1 - s) hre
  rw [hρ]
  exact ρ.property.2.2

/-- Chebyshev's exponential limit at exponent one is equivalent to `RH4`. -/
theorem expRace_one_tendsto_atBot_iff_RH4 : Tendsto (expRace 1) atTop atBot ↔ RH4 := by
  constructor
  · intro h
    exact RH4_of_expRace_one_eventually_le (tendsto_atBot.1 h (0 : ℝ))
  · intro hRH
    exact (expRace_tendsto_atBot_iff_le_alphaStar hRH one_pos).2
      ((by norm_num : (1 : ℝ) ≤ 10).trans (alphaStar_spec hRH).1.1.le)

/-- Fujii's proposed negative-infinity limit fails at exponent 45 unconditionally. -/
theorem expRace_fortyFive_not_tendsto_atBot : ¬ Tendsto (expRace 45) atTop atBot := by
  intro h45
  have h1 := expRace_tendsto_atBot_of_stable one_pos (by norm_num : (1 : ℝ) < 45) h45
  have hRH := RH4_of_expRace_one_eventually_le (tendsto_atBot.1 h1 (0 : ℝ))
  obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_atBot.1 h45 (0 : ℝ))
  obtain ⟨X, hX, hpos⟩ :=
    (expRace_unbounded_both_of_alphaStar_lt hRH (alphaStar_spec hRH).1.2 R 0).1
  exact hpos.not_ge (hR X hX.le)

/-- The same unconditional conclusion for the paper's two-parameter family `S_{45,1}`. -/
theorem fractionalRace_fortyFive_one_not_tendsto_atBot :
    ¬ Tendsto (fractionalRace 45 1) atTop atBot := by
  intro h
  apply expRace_fortyFive_not_tendsto_atBot
  exact (tendsto_congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hX ↦
    fractionalRace_one_eq_expRace (by norm_num : (0 : ℝ) < 45) hX)).mp h

/-- Original inverse scale of Fujii's first conjecture, with the signed sum over odd primes. -/
theorem fujii_exp_prime_sum_fortyFive_not_tendsto_zeroRight :
    ¬ Tendsto (fun x : ℝ ↦ ∑' n : ℕ, primeCoeff n * Real.exp (-((x * n) ^ (45 : ℝ))))
      (𝓝[>] (0 : ℝ)) atBot := by
  intro h
  apply expRace_fortyFive_not_tendsto_atBot
  let f (x : ℝ) := ∑' n : ℕ, primeCoeff n * expKernel 45 (x * n)
  change Tendsto f (𝓝[>] (0 : ℝ)) atBot at h
  have hscale : (f ∘ (fun X : ℝ ↦ X⁻¹)) = expRace 45 := by
    funext X
    change (∑' n : ℕ, primeCoeff n * expKernel 45 (X⁻¹ * n)) =
      ∑' n : ℕ, primeCoeff n * expKernel 45 (n / X)
    exact tsum_congr fun n ↦ by rw [div_eq_mul_inv, mul_comm (n : ℝ) X⁻¹]
  rw [← hscale]
  exact h.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))

end Fujii
