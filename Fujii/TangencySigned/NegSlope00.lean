import Fujii.TangencySignedBlocks

/-! Exact signed strip and block checks at the paper's mesh. -/
namespace Fujii.Tangency.SignedHead.NegSlope00
open SignedFixedPoint

set_option maxRecDepth 131072
set_option maxHeartbeats 0

def caps : Fin 8 → ℤ := ![263851311416810529871032592, -359253822189989244522429236, -335036553240995147481072100, 212922140476627919936713968, 247918641543107537614466058, -43579714075251989977858556, -41800086201611449996932276, 60990019933790792984390234]

private theorem stripe0 : StripTest .negSlope 0 (0 : Fin 8) (caps 0) := by
  change StripTest .negSlope 0 (0 : Fin 8) 263851311416810529871032592
  decide +kernel

private theorem stripe1 : StripTest .negSlope 0 (1 : Fin 8) (caps 1) := by
  change StripTest .negSlope 0 (1 : Fin 8) (-359253822189989244522429236)
  decide +kernel

private theorem stripe2 : StripTest .negSlope 0 (2 : Fin 8) (caps 2) := by
  change StripTest .negSlope 0 (2 : Fin 8) (-335036553240995147481072100)
  decide +kernel

private theorem stripe3 : StripTest .negSlope 0 (3 : Fin 8) (caps 3) := by
  change StripTest .negSlope 0 (3 : Fin 8) 212922140476627919936713968
  decide +kernel

private theorem stripe4 : StripTest .negSlope 0 (4 : Fin 8) (caps 4) := by
  change StripTest .negSlope 0 (4 : Fin 8) 247918641543107537614466058
  decide +kernel

private theorem stripe5 : StripTest .negSlope 0 (5 : Fin 8) (caps 5) := by
  change StripTest .negSlope 0 (5 : Fin 8) (-43579714075251989977858556)
  decide +kernel

private theorem stripe6 : StripTest .negSlope 0 (6 : Fin 8) (caps 6) := by
  change StripTest .negSlope 0 (6 : Fin 8) (-41800086201611449996932276)
  decide +kernel

private theorem stripe7 : StripTest .negSlope 0 (7 : Fin 8) (caps 7) := by
  change StripTest .negSlope 0 (7 : Fin 8) 60990019933790792984390234
  decide +kernel

theorem checked {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) :
    Certificate.block .negSlope r y (0 : Fin 33) ≤ (blockCeiling .negSlope (0 : Fin 6):ℝ)/unit := by
  refine block_sound .negSlope 0 caps ?_ (by decide +kernel) hr hy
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

end Fujii.Tangency.SignedHead.NegSlope00
