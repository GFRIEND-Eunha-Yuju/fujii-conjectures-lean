import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegLeft03
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-1178415532188494678, -13232404499781087826, 17751666951054175892, -5100436736255807066, -946090153080152564, 1993515961543134092, -730013755339272166, 278291031922900794]

private theorem stripe0 : StripTest .negLeft 3 (0 : Fin 8) (caps 0) := by
  change StripTest .negLeft 3 (0 : Fin 8) (-1178415532188494678)
  decide +kernel

private theorem stripe1 : StripTest .negLeft 3 (1 : Fin 8) (caps 1) := by
  change StripTest .negLeft 3 (1 : Fin 8) (-13232404499781087826)
  decide +kernel

private theorem stripe2 : StripTest .negLeft 3 (2 : Fin 8) (caps 2) := by
  change StripTest .negLeft 3 (2 : Fin 8) 17751666951054175892
  decide +kernel

private theorem stripe3 : StripTest .negLeft 3 (3 : Fin 8) (caps 3) := by
  change StripTest .negLeft 3 (3 : Fin 8) (-5100436736255807066)
  decide +kernel

private theorem stripe4 : StripTest .negLeft 3 (4 : Fin 8) (caps 4) := by
  change StripTest .negLeft 3 (4 : Fin 8) (-946090153080152564)
  decide +kernel

private theorem stripe5 : StripTest .negLeft 3 (5 : Fin 8) (caps 5) := by
  change StripTest .negLeft 3 (5 : Fin 8) 1993515961543134092
  decide +kernel

private theorem stripe6 : StripTest .negLeft 3 (6 : Fin 8) (caps 6) := by
  change StripTest .negLeft 3 (6 : Fin 8) (-730013755339272166)
  decide +kernel

private theorem stripe7 : StripTest .negLeft 3 (7 : Fin 8) (caps 7) := by
  change StripTest .negLeft 3 (7 : Fin 8) 278291031922900794
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negLeft r y (3 : Fin 33) ≤ (blockCeiling .negLeft (3 : Fin 6):ℝ)/unit := by
  refine block_sound .negLeft 3 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegLeft03
