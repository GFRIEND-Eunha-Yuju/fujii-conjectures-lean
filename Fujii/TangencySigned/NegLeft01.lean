import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegLeft01
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![2419389924818855174756204, -24729250114436965575164, -671453280268069820337282, 137170270781230443970682, 69758508975926272084268, -72989004232347029398882, 30174606629017459182378, 21353938234112946094794]

private theorem stripe0 : StripTest .negLeft 1 (0 : Fin 8) (caps 0) := by
  change StripTest .negLeft 1 (0 : Fin 8) 2419389924818855174756204
  decide +kernel

private theorem stripe1 : StripTest .negLeft 1 (1 : Fin 8) (caps 1) := by
  change StripTest .negLeft 1 (1 : Fin 8) (-24729250114436965575164)
  decide +kernel

private theorem stripe2 : StripTest .negLeft 1 (2 : Fin 8) (caps 2) := by
  change StripTest .negLeft 1 (2 : Fin 8) (-671453280268069820337282)
  decide +kernel

private theorem stripe3 : StripTest .negLeft 1 (3 : Fin 8) (caps 3) := by
  change StripTest .negLeft 1 (3 : Fin 8) 137170270781230443970682
  decide +kernel

private theorem stripe4 : StripTest .negLeft 1 (4 : Fin 8) (caps 4) := by
  change StripTest .negLeft 1 (4 : Fin 8) 69758508975926272084268
  decide +kernel

private theorem stripe5 : StripTest .negLeft 1 (5 : Fin 8) (caps 5) := by
  change StripTest .negLeft 1 (5 : Fin 8) (-72989004232347029398882)
  decide +kernel

private theorem stripe6 : StripTest .negLeft 1 (6 : Fin 8) (caps 6) := by
  change StripTest .negLeft 1 (6 : Fin 8) 30174606629017459182378
  decide +kernel

private theorem stripe7 : StripTest .negLeft 1 (7 : Fin 8) (caps 7) := by
  change StripTest .negLeft 1 (7 : Fin 8) 21353938234112946094794
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negLeft r y (1 : Fin 33) ≤ (blockCeiling .negLeft (1 : Fin 6):ℝ)/unit := by
  refine block_sound .negLeft 1 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegLeft01
