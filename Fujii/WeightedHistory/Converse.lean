import Fujii.WeightedHistory.Measures
import Fujii.WeightedHistory.Continuation
import Fujii.ExplicitFormulaBridge

/-! Reverse implication for the **log-weighted** historical order-two assertion,
using the functional equation only after obtaining nonvanishing on the right.
The argument needs just eventual nonpositivity, not the size of the divergence. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace Fujii.WeightedHistory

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

/-- The one-sided sign is sufficient for the critical-line conclusion. -/
theorem RH4_of_weighted_eventually_nonpos
    (h : ∀ᶠ x in 𝓝[>] (0 : ℝ), weightedSum x ≤ 0) : RH4 := by
  obtain ⟨_, _, hν, hF⟩ := weighted_measures h
  exact RH4_of_right (beta_ne_zero_of_weighted_measures hν hF)

/-- Fujii [3, Theorem 2] as quoted in the introduction: the reverse implication,
with exactly the printed character, prime range, multiplicative log and shrinking scale. -/
theorem RH4_of_printed_weighted_limit
    (h : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, if n.Prime ∧ 2 < n then
      ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * Real.log n * integerKernel 2 (x*n)
      else 0) (𝓝[>] (0 : ℝ)) atBot) : RH4 := by
  simp only [← weightedSum_eq_printed] at h
  exact RH4_of_weighted_eventually_nonpos (tendsto_atBot.1 h 0)

end Fujii.WeightedHistory
