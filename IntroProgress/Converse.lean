import IntroProgress.Continuation
import IntroProgress.Heat
import Fujii.OriginalConjectures

/-! # The converse in Fujii's unweighted original variable

`OriginalConjectures` supplies the existing prime-sum definition and its coefficient
identity. Neither the conclusion of any GRH theorem nor stable limit transfer is used.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace Fujii.IntroProgress

/-- Functional-equation symmetry of the actual conductor-four L-function converts
right-half-plane nonvanishing into the open-strip critical-line statement. -/
private lemma RH4_of_right (hr : ∀ z : ℂ, 1/2 < z.re → chi4.LFunction z ≠ 0) : RH4 := by
  have hodd : chi4.Odd := by
    change ((ZMod.χ₄ (-1 : ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (-1 : ZMod 4) = -1 from by decide]; norm_num
  have hcomp (z : ℂ) (hz : 0 < z.re) :
      chi4.completedLFunction z = chi4.LFunction z * Gammaℝ (z + 1) := by
    have h := chi4.LFunction_eq_completed_div_gammaFactor z (Or.inr (by decide))
    rw [hodd.gammaFactor_def] at h
    exact ((eq_div_iff (Gammaℝ_ne_zero_of_re_pos (by simpa using (by linarith : 0 < z.re+1)))).mp h).symm
  have hinv : chi4⁻¹ = chi4 := (ZMod.isQuadratic_χ₄.comp (Int.castRingHom ℂ)).inv
  intro s h₀ h₁ hz
  refine le_antisymm (le_of_not_gt fun h ↦ hr s h hz) (le_of_not_gt ?_)
  intro hleft
  have hright : 1/2 < (1-s).re := by rw [sub_re, one_re]; linarith
  have hpos : 0 < (1-s).re := by linarith
  have he := ExplicitFormulaBridge.chi4_isPrimitive.completedLFunction_one_sub s
  rw [hinv, hcomp s h₀, hz, zero_mul, mul_zero, hcomp (1-s) hpos] at he
  exact (mul_ne_zero (hr _ hright) (Gammaℝ_ne_zero_of_re_pos
    (by simpa using (by linarith : 0 < (1-s).re+1)))) he

/-- Only an eventual one-sided upper bound on the actual signed race is needed. -/
theorem RH4_of_expRace_eventually_le {a M : ℝ} (ha : 0 < a)
    (hM : ∀ᶠ X in atTop, expRace a X ≤ M) : RH4 := by
  obtain ⟨_, _, hμ⟩ := exists_expRace_mellin_measure ha hM
  exact RH4_of_right (beta_ne_zero_of_multiplier_measure (stretchedSymbol_multiplier ha) hμ)

/-- The original unweighted inverse-scale limit implies RH for the mod-four L-function.
The argument only needs positivity of the fixed exponent. -/
theorem RH4_of_original_exp_limit {a : ℝ} (ha : 0 < a)
    (h : Tendsto (originalPrimeSum (expKernel a)) (𝓝[>] (0 : ℝ)) atBot) : RH4 := by
  rw [funext (originalPrimeSum_eq_race (expKernel a))] at h
  have hX : Tendsto (expRace a) atTop atBot := tendsto_inverseScale_iff.mp h
  exact RH4_of_expRace_eventually_le ha (tendsto_atBot.1 hX (0 : ℝ))

/-- The unweighted converse restricted to `0 < a < 1`. The full historical equivalence
for `0 < a < 4.19` appears in `IntroProgress.Equivalences`. -/
theorem unweighted_converse_subunit {a : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (h : Tendsto (originalPrimeSum (fun t : ℝ ↦ Real.exp (-(t ^ a)))) (𝓝[>] (0 : ℝ)) atBot) :
    RH4 := RH4_of_original_exp_limit ha.1 h

end Fujii.IntroProgress
