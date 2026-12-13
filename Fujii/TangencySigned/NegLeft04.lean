import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegLeft04
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-57293232238344858, -126669054979741274, 78731709934104102, -18473569506716436, 1353078507466378, 3433196410665470, -3619437666452640, 2621995615081654]

private theorem stripe0 : StripTest .negLeft 4 (0 : Fin 8) (caps 0) := by
  change StripTest .negLeft 4 (0 : Fin 8) (-57293232238344858)
  decide +kernel

private theorem stripe1 : StripTest .negLeft 4 (1 : Fin 8) (caps 1) := by
  change StripTest .negLeft 4 (1 : Fin 8) (-126669054979741274)
  decide +kernel

private theorem stripe2 : StripTest .negLeft 4 (2 : Fin 8) (caps 2) := by
  change StripTest .negLeft 4 (2 : Fin 8) 78731709934104102
  decide +kernel

private theorem stripe3 : StripTest .negLeft 4 (3 : Fin 8) (caps 3) := by
  change StripTest .negLeft 4 (3 : Fin 8) (-18473569506716436)
  decide +kernel

private theorem stripe4 : StripTest .negLeft 4 (4 : Fin 8) (caps 4) := by
  change StripTest .negLeft 4 (4 : Fin 8) 1353078507466378
  decide +kernel

private theorem stripe5 : StripTest .negLeft 4 (5 : Fin 8) (caps 5) := by
  change StripTest .negLeft 4 (5 : Fin 8) 3433196410665470
  decide +kernel

private theorem stripe6 : StripTest .negLeft 4 (6 : Fin 8) (caps 6) := by
  change StripTest .negLeft 4 (6 : Fin 8) (-3619437666452640)
  decide +kernel

private theorem stripe7 : StripTest .negLeft 4 (7 : Fin 8) (caps 7) := by
  change StripTest .negLeft 4 (7 : Fin 8) 2621995615081654
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negLeft r y (4 : Fin 33) ≤ (blockCeiling .negLeft (4 : Fin 6):ℝ)/unit := by
  refine block_sound .negLeft 4 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegLeft04
