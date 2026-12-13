import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Right01
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-2419389924176515498555750, 24729251188166659866962, 671453279830720172843434, -137170270983431141128982, -69758508821230525238808, 72989004154802013669562, -30174606674321647045782, -21353938184254033390386]

private theorem stripe0 : StripTest .right 1 (0 : Fin 8) (caps 0) := by
  change StripTest .right 1 (0 : Fin 8) (-2419389924176515498555750)
  decide +kernel

private theorem stripe1 : StripTest .right 1 (1 : Fin 8) (caps 1) := by
  change StripTest .right 1 (1 : Fin 8) 24729251188166659866962
  decide +kernel

private theorem stripe2 : StripTest .right 1 (2 : Fin 8) (caps 2) := by
  change StripTest .right 1 (2 : Fin 8) 671453279830720172843434
  decide +kernel

private theorem stripe3 : StripTest .right 1 (3 : Fin 8) (caps 3) := by
  change StripTest .right 1 (3 : Fin 8) (-137170270983431141128982)
  decide +kernel

private theorem stripe4 : StripTest .right 1 (4 : Fin 8) (caps 4) := by
  change StripTest .right 1 (4 : Fin 8) (-69758508821230525238808)
  decide +kernel

private theorem stripe5 : StripTest .right 1 (5 : Fin 8) (caps 5) := by
  change StripTest .right 1 (5 : Fin 8) 72989004154802013669562
  decide +kernel

private theorem stripe6 : StripTest .right 1 (6 : Fin 8) (caps 6) := by
  change StripTest .right 1 (6 : Fin 8) (-30174606674321647045782)
  decide +kernel

private theorem stripe7 : StripTest .right 1 (7 : Fin 8) (caps 7) := by
  change StripTest .right 1 (7 : Fin 8) (-21353938184254033390386)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .right r y (1 : Fin 33) ≤ (blockCeiling .right (1 : Fin 6):ℝ)/unit := by
  refine block_sound .right 1 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Right01
