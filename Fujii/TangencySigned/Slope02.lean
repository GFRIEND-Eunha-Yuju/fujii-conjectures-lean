import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Slope02
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![207003227923179972525584, -185128386970771806952138, 74940440319420195261316, 1626771225248326295418, -27571434484710246588204, 21917263369895860192254, 139250225951572319580, -4122364781382157215618]

private theorem stripe0 : StripTest .slope 2 (0 : Fin 8) (caps 0) := by
  change StripTest .slope 2 (0 : Fin 8) 207003227923179972525584
  decide +kernel

private theorem stripe1 : StripTest .slope 2 (1 : Fin 8) (caps 1) := by
  change StripTest .slope 2 (1 : Fin 8) (-185128386970771806952138)
  decide +kernel

private theorem stripe2 : StripTest .slope 2 (2 : Fin 8) (caps 2) := by
  change StripTest .slope 2 (2 : Fin 8) 74940440319420195261316
  decide +kernel

private theorem stripe3 : StripTest .slope 2 (3 : Fin 8) (caps 3) := by
  change StripTest .slope 2 (3 : Fin 8) 1626771225248326295418
  decide +kernel

private theorem stripe4 : StripTest .slope 2 (4 : Fin 8) (caps 4) := by
  change StripTest .slope 2 (4 : Fin 8) (-27571434484710246588204)
  decide +kernel

private theorem stripe5 : StripTest .slope 2 (5 : Fin 8) (caps 5) := by
  change StripTest .slope 2 (5 : Fin 8) 21917263369895860192254
  decide +kernel

private theorem stripe6 : StripTest .slope 2 (6 : Fin 8) (caps 6) := by
  change StripTest .slope 2 (6 : Fin 8) 139250225951572319580
  decide +kernel

private theorem stripe7 : StripTest .slope 2 (7 : Fin 8) (caps 7) := by
  change StripTest .slope 2 (7 : Fin 8) (-4122364781382157215618)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .slope r y (2 : Fin 33) ≤ (blockCeiling .slope (2 : Fin 6):ℝ)/unit := by
  refine block_sound .slope 2 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Slope02
