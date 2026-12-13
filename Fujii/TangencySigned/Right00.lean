import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Right00
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-116191559223257816401216640, 14984562020508660079924290, 86497497419186939491563206, 35313171731846892463421462, -16333982656855227399134116, -8864046361156899800989708, 5440199703297052182601110, 1052766762354552626721454]

private theorem stripe0 : StripTest .right 0 (0 : Fin 8) (caps 0) := by
  change StripTest .right 0 (0 : Fin 8) (-116191559223257816401216640)
  decide +kernel

private theorem stripe1 : StripTest .right 0 (1 : Fin 8) (caps 1) := by
  change StripTest .right 0 (1 : Fin 8) 14984562020508660079924290
  decide +kernel

private theorem stripe2 : StripTest .right 0 (2 : Fin 8) (caps 2) := by
  change StripTest .right 0 (2 : Fin 8) 86497497419186939491563206
  decide +kernel

private theorem stripe3 : StripTest .right 0 (3 : Fin 8) (caps 3) := by
  change StripTest .right 0 (3 : Fin 8) 35313171731846892463421462
  decide +kernel

private theorem stripe4 : StripTest .right 0 (4 : Fin 8) (caps 4) := by
  change StripTest .right 0 (4 : Fin 8) (-16333982656855227399134116)
  decide +kernel

private theorem stripe5 : StripTest .right 0 (5 : Fin 8) (caps 5) := by
  change StripTest .right 0 (5 : Fin 8) (-8864046361156899800989708)
  decide +kernel

private theorem stripe6 : StripTest .right 0 (6 : Fin 8) (caps 6) := by
  change StripTest .right 0 (6 : Fin 8) 5440199703297052182601110
  decide +kernel

private theorem stripe7 : StripTest .right 0 (7 : Fin 8) (caps 7) := by
  change StripTest .right 0 (7 : Fin 8) 1052766762354552626721454
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .right r y (0 : Fin 33) ≤ (blockCeiling .right (0 : Fin 6):ℝ)/unit := by
  refine block_sound .right 0 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Right00
