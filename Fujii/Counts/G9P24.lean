import Fujii.Certificate

namespace Fujii.FiniteRace

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem block_2993179 : Segment 2993179 2994203 224 242 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_2994203 : Segment 2994203 2995227 242 240 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_2995227 : Segment 2995227 2996251 240 242 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_2996251 : Segment 2996251 2997275 242 241 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_2997275 : Segment 2997275 2998299 241 238 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_2998299 : Segment 2998299 2999323 238 244 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

private theorem block_2999323 : Segment 2999323 3000001 244 249 1 0 :=
  segment_of_scan (by decide) (by decide) (by decide +kernel)

theorem part_9_24 : Segment 2993179 3000001 224 249 1 0 :=
  (@segment_join 2993179 2996251 3000001 224 242 249 1 0 0 (@segment_join 2993179 2994203 2996251 224 242 242 1 0 0 block_2993179 (@segment_join 2994203 2995227 2996251 242 240 242 1 0 0 block_2994203 block_2995227)) (@segment_join 2996251 2998299 3000001 242 238 249 1 0 0 (@segment_join 2996251 2997275 2998299 242 241 238 1 0 0 block_2996251 block_2997275) (@segment_join 2998299 2999323 3000001 238 244 249 1 0 0 block_2998299 block_2999323)))

end Fujii.FiniteRace
