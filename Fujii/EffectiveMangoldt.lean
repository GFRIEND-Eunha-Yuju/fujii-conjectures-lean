import Fujii.EffectiveMangoldtTail
import Fujii.EffectiveBetaResidue
import Fujii.EffectiveAssembly

/-! The real contribution of the translated tail and the zero residue in Lemma 2.1.
The finite-interval bound is expressed in terms of the actual starting-line integral. -/
noncomputable section
open MeasureTheory Set
namespace Fujii.EffectiveMangoldt
open CubeBounds

/-- The part of the starting-line integral that still has to be accounted for by the
nontrivial zeros and the displaced Mellin line. -/
def centralWithoutZero (a y : ℝ) : ℝ :=
  (∫ u in (0:ℝ)..2, startingLine a y u).re -
    ∫ u in (0:ℝ)..2, -(logDeriv chi4.LFunction (u:ℂ)).re

/-- The tail and the integrated zero residue together give a strictly negative
contribution, uniformly in every positive scale and order. -/
theorem mangoldt_sub_centralWithoutZero_lt {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    (∑' n : ℕ, mangoldtTerm a X n) - centralWithoutZero a (Real.log X) < -(13/126 : ℝ) := by
  let Z := ∫ u in (0:ℝ)..2, startingLine a (Real.log X) u
  have h := (Complex.re_le_norm (((∑' n, mangoldtTerm a X n : ℝ) : ℂ) - Z)).trans
    (mangoldt_sub_startingLine_norm_le ha hX)
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  unfold centralWithoutZero
  dsimp only [Z] at h
  linarith only [h, integral_neg_logDeriv_beta_lt]

/-- It suffices to bound the finite central integral, with an explicit positive
allowance `13 / 126` from the two already estimated terms. -/
theorem mangoldtUpperAt_of_centralWithoutZero {a X : ℝ} (ha : 0 < a) (hX : 0 < X)
    (h : centralWithoutZero a (Real.log X) ≤ Real.sqrt X / Real.log X *
      (max (EffectiveAssembly.oscillation a (Real.log X)) 0 + 0.44 / Real.log X) +
        100 / (Real.sqrt X * Real.log X) + 13/126) : EffectiveAssembly.MangoldtUpperAt a X := by
  unfold EffectiveAssembly.MangoldtUpperAt
  linarith only [h, mangoldt_sub_centralWithoutZero_lt ha hX]

end Fujii.EffectiveMangoldt
