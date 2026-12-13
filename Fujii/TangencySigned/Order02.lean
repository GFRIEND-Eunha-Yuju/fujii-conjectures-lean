import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Order02
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-34209087269800177760188, -440214517324092205368558, 293646461953749963007976, -79602804931874940035040, -39193216826962695577756, 73400425549084360543510, -18663516241037419679898, -7960393537694631249724]

private theorem stripe0 : StripTest .order 2 (0 : Fin 8) (caps 0) := by
  change StripTest .order 2 (0 : Fin 8) (-34209087269800177760188)
  decide +kernel

private theorem stripe1 : StripTest .order 2 (1 : Fin 8) (caps 1) := by
  change StripTest .order 2 (1 : Fin 8) (-440214517324092205368558)
  decide +kernel

private theorem stripe2 : StripTest .order 2 (2 : Fin 8) (caps 2) := by
  change StripTest .order 2 (2 : Fin 8) 293646461953749963007976
  decide +kernel

private theorem stripe3 : StripTest .order 2 (3 : Fin 8) (caps 3) := by
  change StripTest .order 2 (3 : Fin 8) (-79602804931874940035040)
  decide +kernel

private theorem stripe4 : StripTest .order 2 (4 : Fin 8) (caps 4) := by
  change StripTest .order 2 (4 : Fin 8) (-39193216826962695577756)
  decide +kernel

private theorem stripe5 : StripTest .order 2 (5 : Fin 8) (caps 5) := by
  change StripTest .order 2 (5 : Fin 8) 73400425549084360543510
  decide +kernel

private theorem stripe6 : StripTest .order 2 (6 : Fin 8) (caps 6) := by
  change StripTest .order 2 (6 : Fin 8) (-18663516241037419679898)
  decide +kernel

private theorem stripe7 : StripTest .order 2 (7 : Fin 8) (caps 7) := by
  change StripTest .order 2 (7 : Fin 8) (-7960393537694631249724)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .order r y (2 : Fin 33) ≤ (blockCeiling .order (2 : Fin 6):ℝ)/unit := by
  refine block_sound .order 2 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Order02
