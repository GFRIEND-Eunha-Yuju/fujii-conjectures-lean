import Fujii.Abel
import Fujii.Certificate

/-! Passage from an exact unweighted deficit area to a weighted bound. -/
noncomputable section
namespace Fujii.FiniteRace

theorem mass_segment_debt (w : ℕ → ℝ) {l h : ℕ} {B : ℝ} (hlh : l ≤ h)
    (hw : ∀ j, 0 ≤ binMass w j) (hb : ∀ j, l ≤ j → j < h → binMass w j ≤ B) :
    massBefore w l + (w l-w h) - ((debtBefore h : ℝ) - debtBefore l)*B ≤ massBefore w h := by
  induction h, hlh using Nat.le_induction with
  | base => simp
  | succ h hl ih =>
    have prev := ih (fun n hn hn' => hb n hn (by omega))
    let debt := (1 - delta h).toNat
    have hd : (1:ℝ) - delta h ≤ (debt:ℝ) := by
      have hi : (1:ℤ) - delta h ≤ (debt:ℤ) := Int.self_le_toNat _
      exact_mod_cast hi
    have p := mul_le_mul_of_nonneg_right hd (hw h)
    have q := mul_le_mul_of_nonneg_left (hb h hl (by omega)) (Nat.cast_nonneg (α:=ℝ) debt)
    rw [massBefore_succ, debtBefore_succ, Nat.cast_add]
    change _ + _ - ((_ + (debt:ℝ)) - _) * B ≤ _
    unfold binMass at p q ⊢
    linarith only [prev,p,q]

end Fujii.FiniteRace
