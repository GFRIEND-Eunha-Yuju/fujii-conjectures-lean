import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Right02
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![11570821404443614370798, -836331802180099522900, -1587026186546510167278, 1437516310146449316242, -585606881868090971710, -162409883343479545578, 281994215294827559872, -53931556580182167482]

private theorem stripe0 : StripTest .right 2 (0 : Fin 8) (caps 0) := by
  change StripTest .right 2 (0 : Fin 8) 11570821404443614370798
  decide +kernel

private theorem stripe1 : StripTest .right 2 (1 : Fin 8) (caps 1) := by
  change StripTest .right 2 (1 : Fin 8) (-836331802180099522900)
  decide +kernel

private theorem stripe2 : StripTest .right 2 (2 : Fin 8) (caps 2) := by
  change StripTest .right 2 (2 : Fin 8) (-1587026186546510167278)
  decide +kernel

private theorem stripe3 : StripTest .right 2 (3 : Fin 8) (caps 3) := by
  change StripTest .right 2 (3 : Fin 8) 1437516310146449316242
  decide +kernel

private theorem stripe4 : StripTest .right 2 (4 : Fin 8) (caps 4) := by
  change StripTest .right 2 (4 : Fin 8) (-585606881868090971710)
  decide +kernel

private theorem stripe5 : StripTest .right 2 (5 : Fin 8) (caps 5) := by
  change StripTest .right 2 (5 : Fin 8) (-162409883343479545578)
  decide +kernel

private theorem stripe6 : StripTest .right 2 (6 : Fin 8) (caps 6) := by
  change StripTest .right 2 (6 : Fin 8) 281994215294827559872
  decide +kernel

private theorem stripe7 : StripTest .right 2 (7 : Fin 8) (caps 7) := by
  change StripTest .right 2 (7 : Fin 8) (-53931556580182167482)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .right r y (2 : Fin 33) ≤ (blockCeiling .right (2 : Fin 6):ℝ)/unit := by
  refine block_sound .right 2 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Right02
