import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegSlope01
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![13777204180057541853206384, -25719991703744416148308950, 469578748675715414422896, 6512650076763606929721614, -2193613418098118155094596, 374763771831546258330800, 1445920074750392674100602, -588533528984566937022454]

private theorem stripe0 : StripTest .negSlope 1 (0 : Fin 8) (caps 0) := by
  change StripTest .negSlope 1 (0 : Fin 8) 13777204180057541853206384
  decide +kernel

private theorem stripe1 : StripTest .negSlope 1 (1 : Fin 8) (caps 1) := by
  change StripTest .negSlope 1 (1 : Fin 8) (-25719991703744416148308950)
  decide +kernel

private theorem stripe2 : StripTest .negSlope 1 (2 : Fin 8) (caps 2) := by
  change StripTest .negSlope 1 (2 : Fin 8) 469578748675715414422896
  decide +kernel

private theorem stripe3 : StripTest .negSlope 1 (3 : Fin 8) (caps 3) := by
  change StripTest .negSlope 1 (3 : Fin 8) 6512650076763606929721614
  decide +kernel

private theorem stripe4 : StripTest .negSlope 1 (4 : Fin 8) (caps 4) := by
  change StripTest .negSlope 1 (4 : Fin 8) (-2193613418098118155094596)
  decide +kernel

private theorem stripe5 : StripTest .negSlope 1 (5 : Fin 8) (caps 5) := by
  change StripTest .negSlope 1 (5 : Fin 8) 374763771831546258330800
  decide +kernel

private theorem stripe6 : StripTest .negSlope 1 (6 : Fin 8) (caps 6) := by
  change StripTest .negSlope 1 (6 : Fin 8) 1445920074750392674100602
  decide +kernel

private theorem stripe7 : StripTest .negSlope 1 (7 : Fin 8) (caps 7) := by
  change StripTest .negSlope 1 (7 : Fin 8) (-588533528984566937022454)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negSlope r y (1 : Fin 33) ≤ (blockCeiling .negSlope (1 : Fin 6):ℝ)/unit := by
  refine block_sound .negSlope 1 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegSlope01
