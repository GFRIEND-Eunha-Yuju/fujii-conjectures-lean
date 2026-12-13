import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw30 : checkRows seeds anchor31 anchor30 table30.toList = true := by
  decide +kernel

theorem strip30 : verifyStrip seeds anchors table 30 = true := by
  change true && checkRows seeds anchor31 anchor30 table30.toList = true
  exact raw30

private theorem raw31 : checkRows seeds anchor32 anchor31 table31.toList = true := by
  decide +kernel

theorem strip31 : verifyStrip seeds anchors table 31 = true := by
  change true && checkRows seeds anchor32 anchor31 table31.toList = true
  exact raw31

private theorem raw32 : checkRows seeds anchor33 anchor32 table32.toList = true := by
  decide +kernel

theorem strip32 : verifyStrip seeds anchors table 32 = true := by
  change true && checkRows seeds anchor33 anchor32 table32.toList = true
  exact raw32

private theorem raw33 : checkRows seeds anchor34 anchor33 table33.toList = true := by
  decide +kernel

theorem strip33 : verifyStrip seeds anchors table 33 = true := by
  change true && checkRows seeds anchor34 anchor33 table33.toList = true
  exact raw33

private theorem raw34 : checkRows seeds anchor35 anchor34 table34.toList = true := by
  decide +kernel

theorem strip34 : verifyStrip seeds anchors table 34 = true := by
  change true && checkRows seeds anchor35 anchor34 table34.toList = true
  exact raw34

private theorem raw35 : checkRows seeds anchor36 anchor35 table35.toList = true := by
  decide +kernel

theorem strip35 : verifyStrip seeds anchors table 35 = true := by
  change true && checkRows seeds anchor36 anchor35 table35.toList = true
  exact raw35

end Fujii.Tangency.MeshPrimes
