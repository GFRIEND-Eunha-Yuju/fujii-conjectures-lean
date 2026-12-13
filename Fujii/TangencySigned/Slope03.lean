import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Slope03
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![1991618233904051778252, -1115313180438840531858, 14715346813778663990, 404473569805760628600, -244022011912053675190, 41558254089135283024, 18997743557647784116, -17322686234392414252]

private theorem stripe0 : StripTest .slope 3 (0 : Fin 8) (caps 0) := by
  change StripTest .slope 3 (0 : Fin 8) 1991618233904051778252
  decide +kernel

private theorem stripe1 : StripTest .slope 3 (1 : Fin 8) (caps 1) := by
  change StripTest .slope 3 (1 : Fin 8) (-1115313180438840531858)
  decide +kernel

private theorem stripe2 : StripTest .slope 3 (2 : Fin 8) (caps 2) := by
  change StripTest .slope 3 (2 : Fin 8) 14715346813778663990
  decide +kernel

private theorem stripe3 : StripTest .slope 3 (3 : Fin 8) (caps 3) := by
  change StripTest .slope 3 (3 : Fin 8) 404473569805760628600
  decide +kernel

private theorem stripe4 : StripTest .slope 3 (4 : Fin 8) (caps 4) := by
  change StripTest .slope 3 (4 : Fin 8) (-244022011912053675190)
  decide +kernel

private theorem stripe5 : StripTest .slope 3 (5 : Fin 8) (caps 5) := by
  change StripTest .slope 3 (5 : Fin 8) 41558254089135283024
  decide +kernel

private theorem stripe6 : StripTest .slope 3 (6 : Fin 8) (caps 6) := by
  change StripTest .slope 3 (6 : Fin 8) 18997743557647784116
  decide +kernel

private theorem stripe7 : StripTest .slope 3 (7 : Fin 8) (caps 7) := by
  change StripTest .slope 3 (7 : Fin 8) (-17322686234392414252)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .slope r y (3 : Fin 33) ≤ (blockCeiling .slope (3 : Fin 6):ℝ)/unit := by
  refine block_sound .slope 3 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Slope03
