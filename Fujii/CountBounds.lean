import Fujii.CountBoundsSmall
import Fujii.Regions

/-! Exact deficits at the two exceptional intervals of p. 8, certified from zero. -/
namespace Fujii.FiniteRace

theorem before_26927 : before 26927 = 0 := (region_6 before_26862).1
theorem before_616769 : before 616769 = 1 := (region_7 before_26927).1
theorem before_633883 : before 633883 = 0 := (region_8 before_616769).1
theorem before_3000001 : before 3000001 = 249 := (region_9 before_633883).1

theorem deficit_first : debtBefore 26927 = debtBefore 26833 + 64 := by
  have h₁ := (region_4 before_26833).2.2
  have h₂ := (region_5 before_26861).2.2
  have h₃ := (region_6 before_26862).2.2
  omega

theorem deficit_second : debtBefore 633883 = debtBefore 616769 + 11612 :=
  (region_8 before_616769).2.2

/-- Outside the exceptional intervals the inclusive count is positive. -/
theorem delta_regular {n : ℕ} (hl : 463 ≤ n) (hr : n ≤ 3000000)
    (h₁ : n < 26833 ∨ 26927 ≤ n) (h₂ : n < 616769 ∨ 633883 ≤ n) : 1 ≤ delta n := by
  rcases h₁ with h₁ | h₁
  · exact (region_3 before_463).2.1 n hl h₁
  rcases h₂ with h₂ | h₂
  · exact (region_7 before_26927).2.1 n h₁ h₂
  exact (region_9 before_633883).2.1 n h₂ (by omega)

end Fujii.FiniteRace
