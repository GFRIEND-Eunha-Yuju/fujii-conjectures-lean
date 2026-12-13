import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegLeft05
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-814691349203418, -238409352277998, 171422682118546, -100459352552460, 81049155707178, -30412854528626, -1500670764962, 6401136442136]

private theorem stripe0 : StripTest .negLeft 5 (0 : Fin 8) (caps 0) := by
  change StripTest .negLeft 5 (0 : Fin 8) (-814691349203418)
  decide +kernel

private theorem stripe1 : StripTest .negLeft 5 (1 : Fin 8) (caps 1) := by
  change StripTest .negLeft 5 (1 : Fin 8) (-238409352277998)
  decide +kernel

private theorem stripe2 : StripTest .negLeft 5 (2 : Fin 8) (caps 2) := by
  change StripTest .negLeft 5 (2 : Fin 8) 171422682118546
  decide +kernel

private theorem stripe3 : StripTest .negLeft 5 (3 : Fin 8) (caps 3) := by
  change StripTest .negLeft 5 (3 : Fin 8) (-100459352552460)
  decide +kernel

private theorem stripe4 : StripTest .negLeft 5 (4 : Fin 8) (caps 4) := by
  change StripTest .negLeft 5 (4 : Fin 8) 81049155707178
  decide +kernel

private theorem stripe5 : StripTest .negLeft 5 (5 : Fin 8) (caps 5) := by
  change StripTest .negLeft 5 (5 : Fin 8) (-30412854528626)
  decide +kernel

private theorem stripe6 : StripTest .negLeft 5 (6 : Fin 8) (caps 6) := by
  change StripTest .negLeft 5 (6 : Fin 8) (-1500670764962)
  decide +kernel

private theorem stripe7 : StripTest .negLeft 5 (7 : Fin 8) (caps 7) := by
  change StripTest .negLeft 5 (7 : Fin 8) 6401136442136
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negLeft r y (5 : Fin 33) ≤ (blockCeiling .negLeft (5 : Fin 6):ℝ)/unit := by
  refine block_sound .negLeft 5 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegLeft05
