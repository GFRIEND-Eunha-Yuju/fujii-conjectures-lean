/-
Definitions for Theorem D of `target2-grh-draft.md`, section 1.
-/
import Mathlib

open scoped BigOperators
open Real

namespace Target2

/-- `P_i`: primes `p ∤ N` with `exp(L^a) < p ≤ exp(2 L^a)`, `L = log N`. -/
def markedPrimes (N : ℕ) (a : ℝ) : Set ℕ :=
  {p | p.Prime ∧ ¬ p ∣ N ∧
    exp ((log N) ^ a) < (p : ℝ) ∧ (p : ℝ) ≤ exp (2 * (log N) ^ a)}

/-- `𝒜`: products `p_1 ⋯ p_K` with `p_i ∈ P_i`. -/
def markedProducts (N : ℕ) {K : ℕ} (a : Fin K → ℝ) : Set ℕ :=
  {m | ∃ p : Fin K → ℕ, (∀ i, p i ∈ markedPrimes N (a i)) ∧ m = ∏ i, p i}

/-- Representations `N = p + m * q` with `p`, `q` prime and `m ∈ 𝒜`. -/
def representations (N : ℕ) {K : ℕ} (a : Fin K → ℝ) : Set (ℕ × ℕ × ℕ) :=
  {t | t.1.Prime ∧ t.2.2.Prime ∧ t.2.1 ∈ markedProducts N a ∧ t.1 + t.2.1 * t.2.2 = N}

/-- The number of representations (a finite set: all entries are at most `N`). -/
noncomputable def repCount (N : ℕ) {K : ℕ} (a : Fin K → ℝ) : ℕ :=
  (representations N a).ncard

/-- The twin prime constant `C₂ = ∏_{p > 2} (1 - 1/(p-1)^2)`. -/
noncomputable def twinPrimeConst : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The Goldbach singular series `𝔖(N) = 2 C₂ ∏_{p ∣ N, p > 2} (p-1)/(p-2)`. -/
noncomputable def singularSeries (N : ℕ) : ℝ :=
  2 * twinPrimeConst *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- `m` has no prime factor `≤ Z`. -/
def IsRough (Z : ℝ) (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → Z < (p : ℝ)

/-- The roughness level `Z = exp(L^{0.24})`. -/
noncomputable def roughLevel (N : ℕ) : ℝ := exp ((log N) ^ (0.24 : ℝ))

end Target2
