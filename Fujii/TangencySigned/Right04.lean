import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Right04
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![57293233262967076, 126669054176022098, -78731709867194924, 18473569590290094, -1353078573366436, -3433196369196416, 3619437646661914, -2621995611375312]

private theorem stripe0 : StripTest .right 4 (0 : Fin 8) (caps 0) := by
  change StripTest .right 4 (0 : Fin 8) 57293233262967076
  decide +kernel

private theorem stripe1 : StripTest .right 4 (1 : Fin 8) (caps 1) := by
  change StripTest .right 4 (1 : Fin 8) 126669054176022098
  decide +kernel

private theorem stripe2 : StripTest .right 4 (2 : Fin 8) (caps 2) := by
  change StripTest .right 4 (2 : Fin 8) (-78731709867194924)
  decide +kernel

private theorem stripe3 : StripTest .right 4 (3 : Fin 8) (caps 3) := by
  change StripTest .right 4 (3 : Fin 8) 18473569590290094
  decide +kernel

private theorem stripe4 : StripTest .right 4 (4 : Fin 8) (caps 4) := by
  change StripTest .right 4 (4 : Fin 8) (-1353078573366436)
  decide +kernel

private theorem stripe5 : StripTest .right 4 (5 : Fin 8) (caps 5) := by
  change StripTest .right 4 (5 : Fin 8) (-3433196369196416)
  decide +kernel

private theorem stripe6 : StripTest .right 4 (6 : Fin 8) (caps 6) := by
  change StripTest .right 4 (6 : Fin 8) 3619437646661914
  decide +kernel

private theorem stripe7 : StripTest .right 4 (7 : Fin 8) (caps 7) := by
  change StripTest .right 4 (7 : Fin 8) (-2621995611375312)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .right r y (4 : Fin 33) ≤ (blockCeiling .right (4 : Fin 6):ℝ)/unit := by
  refine block_sound .right 4 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Right04
