import Fujii.TangencySigned.Order00
import Fujii.TangencySigned.Order01
import Fujii.TangencySigned.Order02
import Fujii.TangencySigned.Curvature00
import Fujii.TangencySigned.Curvature01
import Fujii.TangencySigned.Slope00
import Fujii.TangencySigned.Slope01
import Fujii.TangencySigned.Slope02
import Fujii.TangencySigned.Slope03
import Fujii.TangencySigned.Slope04
import Fujii.TangencySigned.NegSlope00
import Fujii.TangencySigned.NegSlope01
import Fujii.TangencySigned.NegSlope02
import Fujii.TangencySigned.NegSlope03
import Fujii.TangencySigned.NegSlope04
import Fujii.TangencySigned.NegLeft00
import Fujii.TangencySigned.NegLeft01
import Fujii.TangencySigned.NegLeft02
import Fujii.TangencySigned.NegLeft03
import Fujii.TangencySigned.NegLeft04
import Fujii.TangencySigned.NegLeft05
import Fujii.TangencySigned.Right00
import Fujii.TangencySigned.Right01
import Fujii.TangencySigned.Right02
import Fujii.TangencySigned.Right03
import Fujii.TangencySigned.Right04
import Fujii.TangencySigned.Right05

/-! Signed low-frequency checks for every channel of the original tangency box. -/
namespace Fujii.Tangency.SignedHead

open SignedFixedPoint
open BlockInterval

set_option maxHeartbeats 2500000
set_option maxRecDepth 131072

/-- Transport only the index and the integer unit. In particular these casts
are not left to definitional equality at a concrete quadrature block. -/
private theorem ofChecked (q : Certificate.Channel) {r y : ℝ}
    (k : Fin 9) (i : Fin 6) (e : k.val = i.val)
    (h : Certificate.block q r y (i.castLE (by decide : 6 ≤ 33)) ≤
      (blockCeiling q i : ℝ) / unit) :
    Certificate.block q r y (k.castLE (by decide : 9 ≤ 33)) ≤ (headCeiling q k : ℝ) / 10^24 := by
  have hi : i.castLE (by decide : 6 ≤ 33) = k.castLE (by decide : 9 ≤ 33) := Fin.ext e.symm
  have hk : i.castLE (by decide : 6 ≤ 9) = k := Fin.ext e.symm
  have hu : (unit : ℝ) = (10 : ℝ)^24 := by norm_num [unit]
  simpa only [blockCeiling, hi, hk, hu] using h

/-- All low-frequency blocks in the five comparisons are enclosed. -/
theorem lowBlocks (q : Certificate.Channel) : LowBlocks q := by
  intro r hr y hy k hk
  cases q with
  | order =>
    change k.val < 3 at hk
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
    rcases hcases with e | e | e
    · exact ofChecked _ k (0 : Fin 6) e (Order00.checked hr hy)
    · exact ofChecked _ k (1 : Fin 6) e (Order01.checked hr hy)
    · exact ofChecked _ k (2 : Fin 6) e (Order02.checked hr hy)
  | curvature =>
    change k.val < 2 at hk
    have hcases : k.val = 0 ∨ k.val = 1 := by omega
    rcases hcases with e | e
    · exact ofChecked _ k (0 : Fin 6) e (Curvature00.checked hr hy)
    · exact ofChecked _ k (1 : Fin 6) e (Curvature01.checked hr hy)
  | slope =>
    change k.val < 5 at hk
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
    rcases hcases with e | e | e | e | e
    · exact ofChecked _ k (0 : Fin 6) e (Slope00.checked hr hy)
    · exact ofChecked _ k (1 : Fin 6) e (Slope01.checked hr hy)
    · exact ofChecked _ k (2 : Fin 6) e (Slope02.checked hr hy)
    · exact ofChecked _ k (3 : Fin 6) e (Slope03.checked hr hy)
    · exact ofChecked _ k (4 : Fin 6) e (Slope04.checked hr hy)
  | negSlope =>
    change k.val < 5 at hk
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by omega
    rcases hcases with e | e | e | e | e
    · exact ofChecked _ k (0 : Fin 6) e (NegSlope00.checked hr hy)
    · exact ofChecked _ k (1 : Fin 6) e (NegSlope01.checked hr hy)
    · exact ofChecked _ k (2 : Fin 6) e (NegSlope02.checked hr hy)
    · exact ofChecked _ k (3 : Fin 6) e (NegSlope03.checked hr hy)
    · exact ofChecked _ k (4 : Fin 6) e (NegSlope04.checked hr hy)
  | negLeft =>
    change k.val < 6 at hk
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
    rcases hcases with e | e | e | e | e | e
    · exact ofChecked _ k (0 : Fin 6) e (NegLeft00.checked hr hy)
    · exact ofChecked _ k (1 : Fin 6) e (NegLeft01.checked hr hy)
    · exact ofChecked _ k (2 : Fin 6) e (NegLeft02.checked hr hy)
    · exact ofChecked _ k (3 : Fin 6) e (NegLeft03.checked hr hy)
    · exact ofChecked _ k (4 : Fin 6) e (NegLeft04.checked hr hy)
    · exact ofChecked _ k (5 : Fin 6) e (NegLeft05.checked hr hy)
  | right =>
    change k.val < 6 at hk
    have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 := by omega
    rcases hcases with e | e | e | e | e | e
    · exact ofChecked _ k (0 : Fin 6) e (Right00.checked hr hy)
    · exact ofChecked _ k (1 : Fin 6) e (Right01.checked hr hy)
    · exact ofChecked _ k (2 : Fin 6) e (Right02.checked hr hy)
    · exact ofChecked _ k (3 : Fin 6) e (Right03.checked hr hy)
    · exact ofChecked _ k (4 : Fin 6) e (Right04.checked hr hy)
    · exact ofChecked _ k (5 : Fin 6) e (Right05.checked hr hy)

/-- The five line and box comparisons, without numerical hypotheses. -/
theorem lineComparisons : LineComparisons := lineComparisons_of_lowBlocks lowBlocks

end Fujii.Tangency.SignedHead
