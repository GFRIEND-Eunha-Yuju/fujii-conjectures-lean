import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegLeft00
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![116191559223744287085718506, -14984562014250707184720800, -86497497422234438025074204, -35313171744399179827721292, 16333982653176700280636466, 8864046365332568101661204, -5440199703815563052125994, -1052766765159336988970628]

private theorem stripe0 : StripTest .negLeft 0 (0 : Fin 8) (caps 0) := by
  change StripTest .negLeft 0 (0 : Fin 8) 116191559223744287085718506
  decide +kernel

private theorem stripe1 : StripTest .negLeft 0 (1 : Fin 8) (caps 1) := by
  change StripTest .negLeft 0 (1 : Fin 8) (-14984562014250707184720800)
  decide +kernel

private theorem stripe2 : StripTest .negLeft 0 (2 : Fin 8) (caps 2) := by
  change StripTest .negLeft 0 (2 : Fin 8) (-86497497422234438025074204)
  decide +kernel

private theorem stripe3 : StripTest .negLeft 0 (3 : Fin 8) (caps 3) := by
  change StripTest .negLeft 0 (3 : Fin 8) (-35313171744399179827721292)
  decide +kernel

private theorem stripe4 : StripTest .negLeft 0 (4 : Fin 8) (caps 4) := by
  change StripTest .negLeft 0 (4 : Fin 8) 16333982653176700280636466
  decide +kernel

private theorem stripe5 : StripTest .negLeft 0 (5 : Fin 8) (caps 5) := by
  change StripTest .negLeft 0 (5 : Fin 8) 8864046365332568101661204
  decide +kernel

private theorem stripe6 : StripTest .negLeft 0 (6 : Fin 8) (caps 6) := by
  change StripTest .negLeft 0 (6 : Fin 8) (-5440199703815563052125994)
  decide +kernel

private theorem stripe7 : StripTest .negLeft 0 (7 : Fin 8) (caps 7) := by
  change StripTest .negLeft 0 (7 : Fin 8) (-1052766765159336988970628)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negLeft r y (0 : Fin 33) ≤ (blockCeiling .negLeft (0 : Fin 6):ℝ)/unit := by
  refine block_sound .negLeft 0 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegLeft00
