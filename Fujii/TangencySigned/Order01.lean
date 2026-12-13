import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Order01
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![32495788963032579472757632, 53957765437625745522149448, -21724243165449039631324782, -10018344578050950281582836, 7779610640225539869171184, -3842962240895436315779870, -2235836902469536897984858, 2509621513369385473666480]

private theorem stripe0 : StripTest .order 1 (0 : Fin 8) (caps 0) := by
  change StripTest .order 1 (0 : Fin 8) 32495788963032579472757632
  decide +kernel

private theorem stripe1 : StripTest .order 1 (1 : Fin 8) (caps 1) := by
  change StripTest .order 1 (1 : Fin 8) 53957765437625745522149448
  decide +kernel

private theorem stripe2 : StripTest .order 1 (2 : Fin 8) (caps 2) := by
  change StripTest .order 1 (2 : Fin 8) (-21724243165449039631324782)
  decide +kernel

private theorem stripe3 : StripTest .order 1 (3 : Fin 8) (caps 3) := by
  change StripTest .order 1 (3 : Fin 8) (-10018344578050950281582836)
  decide +kernel

private theorem stripe4 : StripTest .order 1 (4 : Fin 8) (caps 4) := by
  change StripTest .order 1 (4 : Fin 8) 7779610640225539869171184
  decide +kernel

private theorem stripe5 : StripTest .order 1 (5 : Fin 8) (caps 5) := by
  change StripTest .order 1 (5 : Fin 8) (-3842962240895436315779870)
  decide +kernel

private theorem stripe6 : StripTest .order 1 (6 : Fin 8) (caps 6) := by
  change StripTest .order 1 (6 : Fin 8) (-2235836902469536897984858)
  decide +kernel

private theorem stripe7 : StripTest .order 1 (7 : Fin 8) (caps 7) := by
  change StripTest .order 1 (7 : Fin 8) 2509621513369385473666480
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .order r y (1 : Fin 33) ≤ (blockCeiling .order (1 : Fin 6):ℝ)/unit := by
  refine block_sound .order 1 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Order01
