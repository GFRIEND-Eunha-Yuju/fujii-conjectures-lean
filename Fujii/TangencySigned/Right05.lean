import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Right05
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![814691354301872, 238409348113010, -171422680988604, 100459351930972, -81049155560380, 30412854671002, 1500670611774, -6401136366044]

private theorem stripe0 : StripTest .right 5 (0 : Fin 8) (caps 0) := by
  change StripTest .right 5 (0 : Fin 8) 814691354301872
  decide +kernel

private theorem stripe1 : StripTest .right 5 (1 : Fin 8) (caps 1) := by
  change StripTest .right 5 (1 : Fin 8) 238409348113010
  decide +kernel

private theorem stripe2 : StripTest .right 5 (2 : Fin 8) (caps 2) := by
  change StripTest .right 5 (2 : Fin 8) (-171422680988604)
  decide +kernel

private theorem stripe3 : StripTest .right 5 (3 : Fin 8) (caps 3) := by
  change StripTest .right 5 (3 : Fin 8) 100459351930972
  decide +kernel

private theorem stripe4 : StripTest .right 5 (4 : Fin 8) (caps 4) := by
  change StripTest .right 5 (4 : Fin 8) (-81049155560380)
  decide +kernel

private theorem stripe5 : StripTest .right 5 (5 : Fin 8) (caps 5) := by
  change StripTest .right 5 (5 : Fin 8) 30412854671002
  decide +kernel

private theorem stripe6 : StripTest .right 5 (6 : Fin 8) (caps 6) := by
  change StripTest .right 5 (6 : Fin 8) 1500670611774
  decide +kernel

private theorem stripe7 : StripTest .right 5 (7 : Fin 8) (caps 7) := by
  change StripTest .right 5 (7 : Fin 8) (-6401136366044)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .right r y (5 : Fin 33) ≤ (blockCeiling .right (5 : Fin 6):ℝ)/unit := by
  refine block_sound .right 5 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Right05
