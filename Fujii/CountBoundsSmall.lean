import Fujii.Counts.G0P0
import Fujii.Counts.G1P0
import Fujii.Counts.G2P0
import Fujii.Counts.G3P0
import Fujii.Counts.G4P0
import Fujii.Counts.G5P0

/-! Discharge the incoming count at every cut used by the first sign change. -/
namespace Fujii.FiniteRace

theorem before_three : before 3 = 0 := (part_0_0 before_zero).1
theorem before_five : before 5 = 1 := (part_1_0 before_three).1
theorem before_463 : before 463 = 0 := (part_2_0 before_five).1
theorem before_26833 : before 26833 = 1 := (part_3_0 before_463).1
theorem before_26861 : before 26861 = 0 := (part_4_0 before_26833).1
theorem before_26862 : before 26862 = -1 := (part_5_0 before_26861).1

theorem delta_three_five {n : ℕ} (h1 : 3 ≤ n) (h2 : n < 5) : 1 ≤ delta n :=
  (part_1_0 before_three).2.1 n h1 h2

theorem delta_nonneg_to_first {n : ℕ} (hn : n < 26861) : 0 ≤ delta n := by
  by_cases h0 : n < 3
  · exact (part_0_0 before_zero).2.1 n (by omega) h0
  by_cases h1 : n < 5
  · exact le_trans (by decide : (0:ℤ) ≤ 1) (delta_three_five (by omega) h1)
  by_cases h2 : n < 463
  · exact (part_2_0 before_five).2.1 n (by omega) h2
  by_cases h3 : n < 26833
  · exact le_trans (by decide : (0:ℤ) ≤ 1) ((part_3_0 before_463).2.1 n (by omega) h3)
  exact (part_4_0 before_26833).2.1 n (by omega) hn

theorem delta_first_negative : delta 26861 = -1 := before_26862

end Fujii.FiniteRace
