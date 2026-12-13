import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Slope04
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![17687049484341043502, -8319090943218015192, -1542836480231991506, 1879061901696796764, -1035167043625158772, 498580472890109638, -164613041153536170, -40008000937394626]

private theorem stripe0 : StripTest .slope 4 (0 : Fin 8) (caps 0) := by
  change StripTest .slope 4 (0 : Fin 8) 17687049484341043502
  decide +kernel

private theorem stripe1 : StripTest .slope 4 (1 : Fin 8) (caps 1) := by
  change StripTest .slope 4 (1 : Fin 8) (-8319090943218015192)
  decide +kernel

private theorem stripe2 : StripTest .slope 4 (2 : Fin 8) (caps 2) := by
  change StripTest .slope 4 (2 : Fin 8) (-1542836480231991506)
  decide +kernel

private theorem stripe3 : StripTest .slope 4 (3 : Fin 8) (caps 3) := by
  change StripTest .slope 4 (3 : Fin 8) 1879061901696796764
  decide +kernel

private theorem stripe4 : StripTest .slope 4 (4 : Fin 8) (caps 4) := by
  change StripTest .slope 4 (4 : Fin 8) (-1035167043625158772)
  decide +kernel

private theorem stripe5 : StripTest .slope 4 (5 : Fin 8) (caps 5) := by
  change StripTest .slope 4 (5 : Fin 8) 498580472890109638
  decide +kernel

private theorem stripe6 : StripTest .slope 4 (6 : Fin 8) (caps 6) := by
  change StripTest .slope 4 (6 : Fin 8) (-164613041153536170)
  decide +kernel

private theorem stripe7 : StripTest .slope 4 (7 : Fin 8) (caps 7) := by
  change StripTest .slope 4 (7 : Fin 8) (-40008000937394626)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .slope r y (4 : Fin 33) ≤ (blockCeiling .slope (4 : Fin 6):ℝ)/unit := by
  refine block_sound .slope 4 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Slope04
