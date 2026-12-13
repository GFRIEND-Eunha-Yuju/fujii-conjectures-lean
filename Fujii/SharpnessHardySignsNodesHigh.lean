import Fujii.SharpnessHardySignsNodesHigh00
import Fujii.SharpnessHardySignsNodesHigh01
import Fujii.SharpnessHardySignsNodesHigh02
import Fujii.SharpnessHardySignsNodesHigh03
import Fujii.SharpnessHardySignsNodesHigh04
import Fujii.SharpnessHardySignsNodesHigh05
import Fujii.SharpnessHardySignsNodesHigh06
import Fujii.SharpnessHardySignsNodesHigh07
import Fujii.SharpnessHardySignsNodesHigh08
import Fujii.SharpnessHardySignsNodesHigh09
import Fujii.SharpnessHardySignsNodesHigh10
import Fujii.SharpnessHardySignsNodesHigh11
import Fujii.SharpnessHardySignsNodesHigh12
import Fujii.SharpnessHardySignsNodesHigh13
import Fujii.SharpnessHardySignsNodesHigh14
import Fujii.SharpnessHardySignsNodesHigh15
import Fujii.SharpnessHardySignsNodesHigh16
import Fujii.SharpnessHardySignsNodesHigh17
import Fujii.SharpnessHardySignsNodesHigh18
import Fujii.SharpnessHardySignsNodesHigh19
import Fujii.SharpnessHardySignsNodesHigh20
import Fujii.SharpnessHardySignsNodesHigh21

/-! Checked logarithms and Euler weights for all 6074 odd bases. -/
namespace Fujii.SharpnessHardySigns
set_option maxHeartbeats 3000000
def highNodes : List Node := ((((highNodesPart00 ++ highNodesPart01) ++ (highNodesPart02 ++ (highNodesPart03 ++ highNodesPart04))) ++ ((highNodesPart05 ++ (highNodesPart06 ++ highNodesPart07)) ++ (highNodesPart08 ++ (highNodesPart09 ++ highNodesPart10)))) ++ (((highNodesPart11 ++ highNodesPart12) ++ (highNodesPart13 ++ (highNodesPart14 ++ highNodesPart15))) ++ ((highNodesPart16 ++ (highNodesPart17 ++ highNodesPart18)) ++ (highNodesPart19 ++ (highNodesPart20 ++ highNodesPart21)))))
theorem highNodes_length : highNodes.length = 6074 := by
  simp only [highNodes, List.length_append, Nat.reduceAdd, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len]
theorem highNodes_checked : allFrom (nodeCheck high) 0 highNodes = true := by
  simp only [highNodes, allFrom_append, List.length_append, Nat.zero_add, Nat.reduceAdd, Bool.true_and, highNodesPart00_len, highNodesPart00_ok, highNodesPart01_len, highNodesPart01_ok, highNodesPart02_len, highNodesPart02_ok, highNodesPart03_len, highNodesPart03_ok, highNodesPart04_len, highNodesPart04_ok, highNodesPart05_len, highNodesPart05_ok, highNodesPart06_len, highNodesPart06_ok, highNodesPart07_len, highNodesPart07_ok, highNodesPart08_len, highNodesPart08_ok, highNodesPart09_len, highNodesPart09_ok, highNodesPart10_len, highNodesPart10_ok, highNodesPart11_len, highNodesPart11_ok, highNodesPart12_len, highNodesPart12_ok, highNodesPart13_len, highNodesPart13_ok, highNodesPart14_len, highNodesPart14_ok, highNodesPart15_len, highNodesPart15_ok, highNodesPart16_len, highNodesPart16_ok, highNodesPart17_len, highNodesPart17_ok, highNodesPart18_len, highNodesPart18_ok, highNodesPart19_len, highNodesPart19_ok, highNodesPart20_len, highNodesPart20_ok, highNodesPart21_len, highNodesPart21_ok]
end Fujii.SharpnessHardySigns
