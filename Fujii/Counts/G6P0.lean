import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_26862 : Segment 26862 26927 (-1) 0 (-1) 44 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_6_0 : Segment 26862 26927 (-1) 0 (-1) 44 :=
  block_26862

end Fujii.FiniteRace
