import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegSlope02
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-207003225739834716832268, 185128387922641719025790, -74940439675614653069668, -1626770893813955256002, 27571434744600310525880, -21917263197148419251814, -139250141887766747376, 4122364817848952441754]

private theorem stripe0 : StripTest .negSlope 2 (0 : Fin 8) (caps 0) := by
  change StripTest .negSlope 2 (0 : Fin 8) (-207003225739834716832268)
  decide +kernel

private theorem stripe1 : StripTest .negSlope 2 (1 : Fin 8) (caps 1) := by
  change StripTest .negSlope 2 (1 : Fin 8) 185128387922641719025790
  decide +kernel

private theorem stripe2 : StripTest .negSlope 2 (2 : Fin 8) (caps 2) := by
  change StripTest .negSlope 2 (2 : Fin 8) (-74940439675614653069668)
  decide +kernel

private theorem stripe3 : StripTest .negSlope 2 (3 : Fin 8) (caps 3) := by
  change StripTest .negSlope 2 (3 : Fin 8) (-1626770893813955256002)
  decide +kernel

private theorem stripe4 : StripTest .negSlope 2 (4 : Fin 8) (caps 4) := by
  change StripTest .negSlope 2 (4 : Fin 8) 27571434744600310525880
  decide +kernel

private theorem stripe5 : StripTest .negSlope 2 (5 : Fin 8) (caps 5) := by
  change StripTest .negSlope 2 (5 : Fin 8) (-21917263197148419251814)
  decide +kernel

private theorem stripe6 : StripTest .negSlope 2 (6 : Fin 8) (caps 6) := by
  change StripTest .negSlope 2 (6 : Fin 8) (-139250141887766747376)
  decide +kernel

private theorem stripe7 : StripTest .negSlope 2 (7 : Fin 8) (caps 7) := by
  change StripTest .negSlope 2 (7 : Fin 8) 4122364817848952441754
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negSlope r y (2 : Fin 33) ≤ (blockCeiling .negSlope (2 : Fin 6):ℝ)/unit := by
  refine block_sound .negSlope 2 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegSlope02
