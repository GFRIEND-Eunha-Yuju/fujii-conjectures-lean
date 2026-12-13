import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_26833 : Segment 26833 26861 1 0 0 18 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_4_0 : Segment 26833 26861 1 0 0 18 :=
  block_26833

end Fujii.FiniteRace
