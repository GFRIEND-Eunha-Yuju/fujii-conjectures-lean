import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Curvature01
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![633289693448424250314347034, 132056872373896826324598152, -297057626618621700924890082, 38417896429921259269084148, 55030912416302714310063430, -55144630605639704078756128, 17869504113878416047660530, 23801994548972062605328704]

private theorem stripe0 : StripTest .curvature 1 (0 : Fin 8) (caps 0) := by
  change StripTest .curvature 1 (0 : Fin 8) 633289693448424250314347034
  decide +kernel

private theorem stripe1 : StripTest .curvature 1 (1 : Fin 8) (caps 1) := by
  change StripTest .curvature 1 (1 : Fin 8) 132056872373896826324598152
  decide +kernel

private theorem stripe2 : StripTest .curvature 1 (2 : Fin 8) (caps 2) := by
  change StripTest .curvature 1 (2 : Fin 8) (-297057626618621700924890082)
  decide +kernel

private theorem stripe3 : StripTest .curvature 1 (3 : Fin 8) (caps 3) := by
  change StripTest .curvature 1 (3 : Fin 8) 38417896429921259269084148
  decide +kernel

private theorem stripe4 : StripTest .curvature 1 (4 : Fin 8) (caps 4) := by
  change StripTest .curvature 1 (4 : Fin 8) 55030912416302714310063430
  decide +kernel

private theorem stripe5 : StripTest .curvature 1 (5 : Fin 8) (caps 5) := by
  change StripTest .curvature 1 (5 : Fin 8) (-55144630605639704078756128)
  decide +kernel

private theorem stripe6 : StripTest .curvature 1 (6 : Fin 8) (caps 6) := by
  change StripTest .curvature 1 (6 : Fin 8) 17869504113878416047660530
  decide +kernel

private theorem stripe7 : StripTest .curvature 1 (7 : Fin 8) (caps 7) := by
  change StripTest .curvature 1 (7 : Fin 8) 23801994548972062605328704
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .curvature r y (1 : Fin 33) ≤ (blockCeiling .curvature (1 : Fin 6):ℝ)/unit := by
  refine block_sound .curvature 1 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Curvature01
