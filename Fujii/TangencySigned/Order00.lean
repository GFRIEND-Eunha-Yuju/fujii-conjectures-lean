import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.Order00
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![24427119606287063797909761, 313298584411019972503229856, -151582315300423071659668992, -626319276539684276807168756, -183024334569873956918943194, 209364331061212611265711662, -25432445677588608199814590, -139822193810084358431296626]

private theorem stripe0 : StripTest .order 0 (0 : Fin 8) (caps 0) := by
  change StripTest .order 0 (0 : Fin 8) 24427119606287063797909761
  decide +kernel

private theorem stripe1 : StripTest .order 0 (1 : Fin 8) (caps 1) := by
  change StripTest .order 0 (1 : Fin 8) 313298584411019972503229856
  decide +kernel

private theorem stripe2 : StripTest .order 0 (2 : Fin 8) (caps 2) := by
  change StripTest .order 0 (2 : Fin 8) (-151582315300423071659668992)
  decide +kernel

private theorem stripe3 : StripTest .order 0 (3 : Fin 8) (caps 3) := by
  change StripTest .order 0 (3 : Fin 8) (-626319276539684276807168756)
  decide +kernel

private theorem stripe4 : StripTest .order 0 (4 : Fin 8) (caps 4) := by
  change StripTest .order 0 (4 : Fin 8) (-183024334569873956918943194)
  decide +kernel

private theorem stripe5 : StripTest .order 0 (5 : Fin 8) (caps 5) := by
  change StripTest .order 0 (5 : Fin 8) 209364331061212611265711662
  decide +kernel

private theorem stripe6 : StripTest .order 0 (6 : Fin 8) (caps 6) := by
  change StripTest .order 0 (6 : Fin 8) (-25432445677588608199814590)
  decide +kernel

private theorem stripe7 : StripTest .order 0 (7 : Fin 8) (caps 7) := by
  change StripTest .order 0 (7 : Fin 8) (-139822193810084358431296626)
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .order r y (0 : Fin 33) ≤ (blockCeiling .order (0 : Fin 6):ℝ)/unit := by
  refine block_sound .order 0 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.Order00
