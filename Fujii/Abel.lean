import Fujii.FiniteRace

/-! Finite summation by parts for the inclusive prime-count difference.
An integer bin has mass `w n - w (n+1)` when its survival function is `w`.
The boundary term at the cut is kept explicitly. -/
noncomputable section
open Finset
namespace Fujii.FiniteRace

def binMass (w : ℕ → ℝ) (n : ℕ) := w n - w (n+1)

def massBefore (w : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, (delta j : ℝ) * binMass w j

theorem massBefore_succ (w : ℕ → ℝ) (n : ℕ) :
    massBefore w (n+1) = massBefore w n + (delta n : ℝ) * binMass w n := sum_range_succ ..

/-- The atom at the last prime below `N` is included. -/
theorem abel_prefix (w : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, primeCoeff n * w n = -(massBefore w N + (before N : ℝ) * w N) := by
  induction N with
  | zero => simp [massBefore]
  | succ N ih =>
    rw [sum_range_succ, ih, massBefore_succ]
    simp only [binMass, delta, before_succ, Int.cast_add, step_cast]
    ring

/-- On a segment with `Δ ≥ d`, the weighted area gains at least the net bin mass times `d`. -/
theorem mass_segment (w : ℕ → ℝ) {l h : ℕ} {d : ℝ} (hlh : l ≤ h)
    (hw : ∀ n, 0 ≤ binMass w n) (hd : ∀ n, l ≤ n → n < h → d ≤ (delta n : ℝ)) :
    massBefore w l + d * (w l - w h) ≤ massBefore w h := by
  induction h, hlh using Nat.le_induction with
  | base => simp
  | succ h hl ih =>
    have hprev := ih (fun n hn hn' => hd n hn (by omega))
    have hnew := mul_le_mul_of_nonneg_right (hd h hl (by omega)) (hw h)
    rw [massBefore_succ]
    unfold binMass at hnew ⊢
    linarith

end Fujii.FiniteRace
