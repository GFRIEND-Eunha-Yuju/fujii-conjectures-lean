import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegSlope03
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-1991618215386237287128, 1115313192524814852222, -14715337356249672810, -404473564988577174204, 244022014293590634230, -41558252604982794628, -18997742973008656724, 17322686558009916900]

private theorem stripe0 : StripTest .negSlope 3 (0 : Fin 8) (caps 0) := by
  change StripTest .negSlope 3 (0 : Fin 8) (-1991618215386237287128)
  decide +kernel

private theorem stripe1 : StripTest .negSlope 3 (1 : Fin 8) (caps 1) := by
  change StripTest .negSlope 3 (1 : Fin 8) 1115313192524814852222
  decide +kernel

private theorem stripe2 : StripTest .negSlope 3 (2 : Fin 8) (caps 2) := by
  change StripTest .negSlope 3 (2 : Fin 8) (-14715337356249672810)
  decide +kernel

private theorem stripe3 : StripTest .negSlope 3 (3 : Fin 8) (caps 3) := by
  change StripTest .negSlope 3 (3 : Fin 8) (-404473564988577174204)
  decide +kernel

private theorem stripe4 : StripTest .negSlope 3 (4 : Fin 8) (caps 4) := by
  change StripTest .negSlope 3 (4 : Fin 8) 244022014293590634230
  decide +kernel

private theorem stripe5 : StripTest .negSlope 3 (5 : Fin 8) (caps 5) := by
  change StripTest .negSlope 3 (5 : Fin 8) (-41558252604982794628)
  decide +kernel

private theorem stripe6 : StripTest .negSlope 3 (6 : Fin 8) (caps 6) := by
  change StripTest .negSlope 3 (6 : Fin 8) (-18997742973008656724)
  decide +kernel

private theorem stripe7 : StripTest .negSlope 3 (7 : Fin 8) (caps 7) := by
  change StripTest .negSlope 3 (7 : Fin 8) 17322686558009916900
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negSlope r y (3 : Fin 33) ≤ (blockCeiling .negSlope (3 : Fin 6):ℝ)/unit := by
  refine block_sound .negSlope 3 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegSlope03
