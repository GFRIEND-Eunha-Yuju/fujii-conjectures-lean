import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegSlope04
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-17687049261948801146, 8319091065531818992, 1542836551602060654, -1879061865745775216, 1035167058245216288, -498580463447011010, 164613045992545350, 40008004156208058]

private theorem stripe0 : StripTest .negSlope 4 (0 : Fin 8) (caps 0) := by
  change StripTest .negSlope 4 (0 : Fin 8) (-17687049261948801146)
  decide +kernel

private theorem stripe1 : StripTest .negSlope 4 (1 : Fin 8) (caps 1) := by
  change StripTest .negSlope 4 (1 : Fin 8) 8319091065531818992
  decide +kernel

private theorem stripe2 : StripTest .negSlope 4 (2 : Fin 8) (caps 2) := by
  change StripTest .negSlope 4 (2 : Fin 8) 1542836551602060654
  decide +kernel

private theorem stripe3 : StripTest .negSlope 4 (3 : Fin 8) (caps 3) := by
  change StripTest .negSlope 4 (3 : Fin 8) (-1879061865745775216)
  decide +kernel

private theorem stripe4 : StripTest .negSlope 4 (4 : Fin 8) (caps 4) := by
  change StripTest .negSlope 4 (4 : Fin 8) 1035167058245216288
  decide +kernel

private theorem stripe5 : StripTest .negSlope 4 (5 : Fin 8) (caps 5) := by
  change StripTest .negSlope 4 (5 : Fin 8) (-498580463447011010)
  decide +kernel

private theorem stripe6 : StripTest .negSlope 4 (6 : Fin 8) (caps 6) := by
  change StripTest .negSlope 4 (6 : Fin 8) 164613045992545350
  decide +kernel

private theorem stripe7 : StripTest .negSlope 4 (7 : Fin 8) (caps 7) := by
  change StripTest .negSlope 4 (7 : Fin 8) 40008004156208058
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negSlope r y (4 : Fin 33) ≤ (blockCeiling .negSlope (4 : Fin 6):ℝ)/unit := by
  refine block_sound .negSlope 4 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegSlope04
