import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! This file uses the actual `riemannZeta` in the frozen Mathlib. The premise is the
body of `RiemannHypothesisUpTo` in smmercuri/zeta, and the conclusion is the body of
`Goals.FiniteRH` in Garald1's RSBounds. It does not import either external proof. -/
namespace Fujii.PrimeRouteReview

/-- A closed height in the critical strip follows from the producer at any strictly larger
open height. Positive real part alone rules out every negative even integer. -/
theorem finite_zero_adapter {A T : ℝ} (hAT : A < T)
    (h : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) →
      s ≠ 1 → |s.im| < T → s.re = 1/2) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ A → ρ.re = 1/2 := by
  intro s hz hlo hhi him
  apply h s hz _ _ (him.trans_lt hAT)
  · rintro ⟨n, rfl⟩
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp [Complex.mul_re] at hlo
    linarith
  · rintro rfl
    simp at hhi

/-- Exact published heights, difference 1170. No functional equation or symmetry is needed. -/
theorem finite_zero_adapter_1894439
    (h : ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) →
      s ≠ 1 → |s.im| < (1895609:ℝ) → s.re = 1/2) :
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ (1894439:ℝ) → ρ.re = 1/2 :=
  finite_zero_adapter (by norm_num : (1894439:ℝ) < 1895609) h

end Fujii.PrimeRouteReview
