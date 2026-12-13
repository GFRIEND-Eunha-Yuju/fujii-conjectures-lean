/- Source: CGandGameEngineLearner/goldbach-proofs at d55dbbb417bb4e5f3a36f8401180c1a0057e90f9.
   File: HadamardZeroSet.lean. Local module imports are rebased under Fujii. -/
import Fujii.BetaZeroMassHadamardBasic

/- Adapted from the linnik-69-slab reference proof by JiangZhexin. Copyright (c) 2026 Nicholas Bulka. All rights reserved. Apache-2.0. -/
open scoped BigOperators

namespace Hadamard

structure ZeroSet (f : ℂ → ℂ) where
  
  Zero : Type
  
  z : Zero → ℂ
  
  isZero : ∀ ρ : Zero, f (z ρ) = 0

noncomputable def canonicalProductZeroSet
    {f : ℂ → ℂ} (Z : ZeroSet f) [Countable Z.Zero] (s : ℂ) : ℂ :=
  ∏' ρ : Z.Zero, weierstrass_E 1 (s / Z.z ρ)

end Hadamard
