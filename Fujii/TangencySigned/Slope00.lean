import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Slope00
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-263851311396301466556785304, 359253822262554010774458848, 335036553399184846896206260, -212922140267964033514155152, -247918641351410602376707670, 43579714221306611182443856, 41800086318340004588652688, -60990019820782942381040998]

private theorem stripe0 : StripTest .slope 0 (0 : Fin 8) (caps 0) := by
  change StripTest .slope 0 (0 : Fin 8) (-263851311396301466556785304)
  decide +kernel

private theorem stripe1 : StripTest .slope 0 (1 : Fin 8) (caps 1) := by
  change StripTest .slope 0 (1 : Fin 8) 359253822262554010774458848
  decide +kernel

private theorem stripe2 : StripTest .slope 0 (2 : Fin 8) (caps 2) := by
  change StripTest .slope 0 (2 : Fin 8) 335036553399184846896206260
  decide +kernel

private theorem stripe3 : StripTest .slope 0 (3 : Fin 8) (caps 3) := by
  change StripTest .slope 0 (3 : Fin 8) (-212922140267964033514155152)
  decide +kernel

private theorem stripe4 : StripTest .slope 0 (4 : Fin 8) (caps 4) := by
  change StripTest .slope 0 (4 : Fin 8) (-247918641351410602376707670)
  decide +kernel

private theorem stripe5 : StripTest .slope 0 (5 : Fin 8) (caps 5) := by
  change StripTest .slope 0 (5 : Fin 8) 43579714221306611182443856
  decide +kernel

private theorem stripe6 : StripTest .slope 0 (6 : Fin 8) (caps 6) := by
  change StripTest .slope 0 (6 : Fin 8) 41800086318340004588652688
  decide +kernel

private theorem stripe7 : StripTest .slope 0 (7 : Fin 8) (caps 7) := by
  change StripTest .slope 0 (7 : Fin 8) (-60990019820782942381040998)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .slope r y (0 : Fin 33) ≤ (blockCeiling .slope (0 : Fin 6):ℝ)/unit := by
  refine block_sound .slope 0 caps ?_ (by decide +kernel) hr hy
  intro a
  fin_cases a
  · exact stripe0
  · exact stripe1
  · exact stripe2
  · exact stripe3
  · exact stripe4
  · exact stripe5
  · exact stripe6
  · exact stripe7

end Fujii.Tangency.SignedHead.Slope00
