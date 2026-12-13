import Fujii.TangencyMeshPrimeData
import Fujii.TangencyMeshPrimeSweep

namespace Fujii.Tangency.MeshPrimes

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem raw36 : checkRows seeds anchor37 anchor36 table36.toList = true := by
  decide +kernel

theorem strip36 : verifyStrip seeds anchors table 36 = true := by
  change true && checkRows seeds anchor37 anchor36 table36.toList = true
  exact raw36

private theorem raw37 : checkRows seeds anchor38 anchor37 table37.toList = true := by
  decide +kernel

theorem strip37 : verifyStrip seeds anchors table 37 = true := by
  change true && checkRows seeds anchor38 anchor37 table37.toList = true
  exact raw37

private theorem raw38 : checkRows seeds anchor39 anchor38 table38.toList = true := by
  decide +kernel

theorem strip38 : verifyStrip seeds anchors table 38 = true := by
  change true && checkRows seeds anchor39 anchor38 table38.toList = true
  exact raw38

private theorem raw39 : checkRows seeds anchor40 anchor39 table39.toList = true := by
  decide +kernel

theorem strip39 : verifyStrip seeds anchors table 39 = true := by
  change true && checkRows seeds anchor40 anchor39 table39.toList = true
  exact raw39

private theorem raw40 : checkRows seeds anchor41 anchor40 table40.toList = true := by
  decide +kernel

theorem strip40 : verifyStrip seeds anchors table 40 = true := by
  change true && checkRows seeds anchor41 anchor40 table40.toList = true
  exact raw40

private theorem raw41 : checkRows seeds anchor42 anchor41 table41.toList = true := by
  decide +kernel

theorem strip41 : verifyStrip seeds anchors table 41 = true := by
  change true && checkRows seeds anchor42 anchor41 table41.toList = true
  exact raw41

end Fujii.Tangency.MeshPrimes
