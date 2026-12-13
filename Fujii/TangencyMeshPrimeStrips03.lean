import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw18 : checkRows seeds anchor19 anchor18 table18.toList = true := by
  decide +kernel

theorem strip18 : verifyStrip seeds anchors table 18 = true := by
  change true && checkRows seeds anchor19 anchor18 table18.toList = true
  exact raw18

private theorem raw19 : checkRows seeds anchor20 anchor19 table19.toList = true := by
  decide +kernel

theorem strip19 : verifyStrip seeds anchors table 19 = true := by
  change true && checkRows seeds anchor20 anchor19 table19.toList = true
  exact raw19

private theorem raw20 : checkRows seeds anchor21 anchor20 table20.toList = true := by
  decide +kernel

theorem strip20 : verifyStrip seeds anchors table 20 = true := by
  change true && checkRows seeds anchor21 anchor20 table20.toList = true
  exact raw20

private theorem raw21 : checkRows seeds anchor22 anchor21 table21.toList = true := by
  decide +kernel

theorem strip21 : verifyStrip seeds anchors table 21 = true := by
  change true && checkRows seeds anchor22 anchor21 table21.toList = true
  exact raw21

private theorem raw22 : checkRows seeds anchor23 anchor22 table22.toList = true := by
  decide +kernel

theorem strip22 : verifyStrip seeds anchors table 22 = true := by
  change true && checkRows seeds anchor23 anchor22 table22.toList = true
  exact raw22

private theorem raw23 : checkRows seeds anchor24 anchor23 table23.toList = true := by
  decide +kernel

theorem strip23 : verifyStrip seeds anchors table 23 = true := by
  change true && checkRows seeds anchor24 anchor23 table23.toList = true
  exact raw23

end Fujii.Tangency.MeshPrimes
