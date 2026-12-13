import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_0 : Segment 0 3 0 0 0 3 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_0_0 : Segment 0 3 0 0 0 3 :=
  block_0

end Fujii.FiniteRace
