import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Slope01
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-13777204106797775708446484, 25719991766105310638499602, -469578705903365591202720, -6512650057498883082778778, 2193613429209035678749476, -374763764692244898209292, -1445920068218143312404382, 588533533460692354812030]

private theorem stripe0 : StripTest .slope 1 (0 : Fin 8) (caps 0) := by
  change StripTest .slope 1 (0 : Fin 8) (-13777204106797775708446484)
  decide +kernel

private theorem stripe1 : StripTest .slope 1 (1 : Fin 8) (caps 1) := by
  change StripTest .slope 1 (1 : Fin 8) 25719991766105310638499602
  decide +kernel

private theorem stripe2 : StripTest .slope 1 (2 : Fin 8) (caps 2) := by
  change StripTest .slope 1 (2 : Fin 8) (-469578705903365591202720)
  decide +kernel

private theorem stripe3 : StripTest .slope 1 (3 : Fin 8) (caps 3) := by
  change StripTest .slope 1 (3 : Fin 8) (-6512650057498883082778778)
  decide +kernel

private theorem stripe4 : StripTest .slope 1 (4 : Fin 8) (caps 4) := by
  change StripTest .slope 1 (4 : Fin 8) 2193613429209035678749476
  decide +kernel

private theorem stripe5 : StripTest .slope 1 (5 : Fin 8) (caps 5) := by
  change StripTest .slope 1 (5 : Fin 8) (-374763764692244898209292)
  decide +kernel

private theorem stripe6 : StripTest .slope 1 (6 : Fin 8) (caps 6) := by
  change StripTest .slope 1 (6 : Fin 8) (-1445920068218143312404382)
  decide +kernel

private theorem stripe7 : StripTest .slope 1 (7 : Fin 8) (caps 7) := by
  change StripTest .slope 1 (7 : Fin 8) 588533533460692354812030
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .slope r y (1 : Fin 33) ≤ (blockCeiling .slope (1 : Fin 6):ℝ)/unit := by
  refine block_sound .slope 1 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Slope01
