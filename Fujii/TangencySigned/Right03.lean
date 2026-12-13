import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Right03
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![1178415648012100484, 13232404412223229688, -17751666921186579012, 5100436752393834700, 946090136298817180, -1993515955314341666, 730013755164427560, -278291032485491898]

private theorem stripe0 : StripTest .right 3 (0 : Fin 8) (caps 0) := by
  change StripTest .right 3 (0 : Fin 8) 1178415648012100484
  decide +kernel

private theorem stripe1 : StripTest .right 3 (1 : Fin 8) (caps 1) := by
  change StripTest .right 3 (1 : Fin 8) 13232404412223229688
  decide +kernel

private theorem stripe2 : StripTest .right 3 (2 : Fin 8) (caps 2) := by
  change StripTest .right 3 (2 : Fin 8) (-17751666921186579012)
  decide +kernel

private theorem stripe3 : StripTest .right 3 (3 : Fin 8) (caps 3) := by
  change StripTest .right 3 (3 : Fin 8) 5100436752393834700
  decide +kernel

private theorem stripe4 : StripTest .right 3 (4 : Fin 8) (caps 4) := by
  change StripTest .right 3 (4 : Fin 8) 946090136298817180
  decide +kernel

private theorem stripe5 : StripTest .right 3 (5 : Fin 8) (caps 5) := by
  change StripTest .right 3 (5 : Fin 8) (-1993515955314341666)
  decide +kernel

private theorem stripe6 : StripTest .right 3 (6 : Fin 8) (caps 6) := by
  change StripTest .right 3 (6 : Fin 8) 730013755164427560
  decide +kernel

private theorem stripe7 : StripTest .right 3 (7 : Fin 8) (caps 7) := by
  change StripTest .right 3 (7 : Fin 8) (-278291032485491898)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .right r y (3 : Fin 33) ≤ (blockCeiling .right (3 : Fin 6):ℝ)/unit := by
  refine block_sound .right 3 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Right03
