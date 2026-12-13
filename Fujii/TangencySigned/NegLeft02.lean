import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegLeft02
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![-11570821405277837377412, 836331793284629600278, 1587026192375205956514, -1437516311769096410778, 585606881064192536368, 162409884800321254668, -281994215675324145986, 53931556417609598366]

private theorem stripe0 : StripTest .negLeft 2 (0 : Fin 8) (caps 0) := by
  change StripTest .negLeft 2 (0 : Fin 8) (-11570821405277837377412)
  decide +kernel

private theorem stripe1 : StripTest .negLeft 2 (1 : Fin 8) (caps 1) := by
  change StripTest .negLeft 2 (1 : Fin 8) 836331793284629600278
  decide +kernel

private theorem stripe2 : StripTest .negLeft 2 (2 : Fin 8) (caps 2) := by
  change StripTest .negLeft 2 (2 : Fin 8) 1587026192375205956514
  decide +kernel

private theorem stripe3 : StripTest .negLeft 2 (3 : Fin 8) (caps 3) := by
  change StripTest .negLeft 2 (3 : Fin 8) (-1437516311769096410778)
  decide +kernel

private theorem stripe4 : StripTest .negLeft 2 (4 : Fin 8) (caps 4) := by
  change StripTest .negLeft 2 (4 : Fin 8) 585606881064192536368
  decide +kernel

private theorem stripe5 : StripTest .negLeft 2 (5 : Fin 8) (caps 5) := by
  change StripTest .negLeft 2 (5 : Fin 8) 162409884800321254668
  decide +kernel

private theorem stripe6 : StripTest .negLeft 2 (6 : Fin 8) (caps 6) := by
  change StripTest .negLeft 2 (6 : Fin 8) (-281994215675324145986)
  decide +kernel

private theorem stripe7 : StripTest .negLeft 2 (7 : Fin 8) (caps 7) := by
  change StripTest .negLeft 2 (7 : Fin 8) 53931556417609598366
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negLeft r y (2 : Fin 33) ≤ (blockCeiling .negLeft (2 : Fin 6):ℝ)/unit := by
  refine block_sound .negLeft 2 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegLeft02
