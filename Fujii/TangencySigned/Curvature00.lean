import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Curvature00
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-418290377357659476833615967, 1750649642646854247570353102, -921551758736459085902945938, -3137147374447050000037598962, 35576790204505193172533024, 1332895189194246280817678148, -723997650360609490674170658, -570308210652669564994743266]

private theorem stripe0 : StripTest .curvature 0 (0 : Fin 8) (caps 0) := by
  change StripTest .curvature 0 (0 : Fin 8) (-418290377357659476833615967)
  decide +kernel

private theorem stripe1 : StripTest .curvature 0 (1 : Fin 8) (caps 1) := by
  change StripTest .curvature 0 (1 : Fin 8) 1750649642646854247570353102
  decide +kernel

private theorem stripe2 : StripTest .curvature 0 (2 : Fin 8) (caps 2) := by
  change StripTest .curvature 0 (2 : Fin 8) (-921551758736459085902945938)
  decide +kernel

private theorem stripe3 : StripTest .curvature 0 (3 : Fin 8) (caps 3) := by
  change StripTest .curvature 0 (3 : Fin 8) (-3137147374447050000037598962)
  decide +kernel

private theorem stripe4 : StripTest .curvature 0 (4 : Fin 8) (caps 4) := by
  change StripTest .curvature 0 (4 : Fin 8) 35576790204505193172533024
  decide +kernel

private theorem stripe5 : StripTest .curvature 0 (5 : Fin 8) (caps 5) := by
  change StripTest .curvature 0 (5 : Fin 8) 1332895189194246280817678148
  decide +kernel

private theorem stripe6 : StripTest .curvature 0 (6 : Fin 8) (caps 6) := by
  change StripTest .curvature 0 (6 : Fin 8) (-723997650360609490674170658)
  decide +kernel

private theorem stripe7 : StripTest .curvature 0 (7 : Fin 8) (caps 7) := by
  change StripTest .curvature 0 (7 : Fin 8) (-570308210652669564994743266)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .curvature r y (0 : Fin 33) ≤ (blockCeiling .curvature (0 : Fin 6):ℝ)/unit := by
  refine block_sound .curvature 0 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Curvature00
