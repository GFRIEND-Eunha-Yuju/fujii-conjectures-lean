import Fujii.HardyHigh.Row0115Part00
import Fujii.HardyHigh.Row0115Part01
import Fujii.HardyHigh.Row0115Part02
import Fujii.HardyHigh.Row0115Part03
import Fujii.HardyHigh.Row0115Part04
import Fujii.HardyHigh.Row0115Part05
import Fujii.HardyHigh.Row0115Part06
import Fujii.HardyHigh.Row0115Part07
import Fujii.HardyHigh.Row0115Part08
import Fujii.HardyHigh.Row0115Part09
import Fujii.HardyHigh.Row0115Part10
import Fujii.HardyHigh.Row0115Part11
import Fujii.HardyHigh.Row0115Part12
import Fujii.HardyHigh.Row0115Part13
import Fujii.HardyHigh.Row0115Part14
import Fujii.HardyHigh.Row0115Part15
import Fujii.HardyHigh.Row0115Part16
import Fujii.HardyHigh.Row0115Part17
import Fujii.HardyHigh.Row0115Part18
import Fujii.HardyHigh.Row0115Part19
import Fujii.HardyHigh.Row0115Part20
import Fujii.HardyHigh.Row0115Part21
import Fujii.SharpnessHardySignsNodesHigh
import Fujii.SharpnessHardySignsEndpoint
import Fujii.SharpnessHardySignsReplay

/-! The exact sign change at both original dyadic endpoints of one catalog row. -/
open Fujii.SharpnessHardySigns Fujii.SharpnessFine.PairBounds
open Fujii.SharpnessZeroCatalog (betaHardy)
open Fujii.HardyHigh

namespace Fujii.HardyHigh
set_option maxRecDepth 131072
set_option maxHeartbeats 0

private def loBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0115Part00.lo⟩,
  ⟨highNodesPart01, Row0115Part01.lo⟩,
  ⟨highNodesPart02, Row0115Part02.lo⟩,
  ⟨highNodesPart03, Row0115Part03.lo⟩,
  ⟨highNodesPart04, Row0115Part04.lo⟩,
  ⟨highNodesPart05, Row0115Part05.lo⟩,
  ⟨highNodesPart06, Row0115Part06.lo⟩,
  ⟨highNodesPart07, Row0115Part07.lo⟩,
  ⟨highNodesPart08, Row0115Part08.lo⟩,
  ⟨highNodesPart09, Row0115Part09.lo⟩,
  ⟨highNodesPart10, Row0115Part10.lo⟩,
  ⟨highNodesPart11, Row0115Part11.lo⟩,
  ⟨highNodesPart12, Row0115Part12.lo⟩,
  ⟨highNodesPart13, Row0115Part13.lo⟩,
  ⟨highNodesPart14, Row0115Part14.lo⟩,
  ⟨highNodesPart15, Row0115Part15.lo⟩,
  ⟨highNodesPart16, Row0115Part16.lo⟩,
  ⟨highNodesPart17, Row0115Part17.lo⟩,
  ⟨highNodesPart18, Row0115Part18.lo⟩,
  ⟨highNodesPart19, Row0115Part19.lo⟩,
  ⟨highNodesPart20, Row0115Part20.lo⟩,
  ⟨highNodesPart21, Row0115Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xbd7de21d751af9a0d16c28a252682bd86456aa6c64194c6154ce4c28cf8803ec1d470fe67cbf32dee7082ecebb50391fe16022791f48e761d68ddfade92a9d3b8c913ad2dd9fc16a427b265cdae62b9202f80714dad90c5f0b265f81837fdd42df7b2c674275b6cdd8c63330fd4b4f405241a65ca8a7f6e501943aedafe425d7d7828dcfecfd523b9a346f03b8d1ee1e0cfc7fe30aeec7475ba6ca2ff2085d2379c5d610fb77e180541dcdf15813784677d4603f16fc1b802fed59dce1b6ea58636f4c4fc0a7abaa4fdb39a50d755525ac2c997b71fd3a5b1ccd096cdde4cc12143d42a2f0856886602ca618824b60f24b09de18109c9d8da392679a93013bfc14291b557406a10e7fdc8d918ae5ba7e7437d36d586711ed3ccde9e7ac2c0f6a28a7af2ed9fe4791ada049ea9253cec4f5790261f47031b86b4bf281802822ef5b2c389f15bcdd39c98ed6dafe746aa1452652b8c22e5ad258ea51e39fed6cd6fa4d4a8a364a7d789c5a09d63c84589cd9d4e0fa666f39e73c500f37aeba6d4a27c253ab260727a6bf91875ef240042e98eeaa71673b479944a0488867c8d028794db9e380b3a5f4ff9ea17b5694b69572 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0115Part00.lo_sum,
    Row0115Part01.lo_sum,
    Row0115Part02.lo_sum,
    Row0115Part03.lo_sum,
    Row0115Part04.lo_sum,
    Row0115Part05.lo_sum,
    Row0115Part06.lo_sum,
    Row0115Part07.lo_sum,
    Row0115Part08.lo_sum,
    Row0115Part09.lo_sum,
    Row0115Part10.lo_sum,
    Row0115Part11.lo_sum,
    Row0115Part12.lo_sum,
    Row0115Part13.lo_sum,
    Row0115Part14.lo_sum,
    Row0115Part15.lo_sum,
    Row0115Part16.lo_sum,
    Row0115Part17.lo_sum,
    Row0115Part18.lo_sum,
    Row0115Part19.lo_sum,
    Row0115Part20.lo_sum,
    Row0115Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0115Part00.hi⟩,
  ⟨highNodesPart01, Row0115Part01.hi⟩,
  ⟨highNodesPart02, Row0115Part02.hi⟩,
  ⟨highNodesPart03, Row0115Part03.hi⟩,
  ⟨highNodesPart04, Row0115Part04.hi⟩,
  ⟨highNodesPart05, Row0115Part05.hi⟩,
  ⟨highNodesPart06, Row0115Part06.hi⟩,
  ⟨highNodesPart07, Row0115Part07.hi⟩,
  ⟨highNodesPart08, Row0115Part08.hi⟩,
  ⟨highNodesPart09, Row0115Part09.hi⟩,
  ⟨highNodesPart10, Row0115Part10.hi⟩,
  ⟨highNodesPart11, Row0115Part11.hi⟩,
  ⟨highNodesPart12, Row0115Part12.hi⟩,
  ⟨highNodesPart13, Row0115Part13.hi⟩,
  ⟨highNodesPart14, Row0115Part14.hi⟩,
  ⟨highNodesPart15, Row0115Part15.hi⟩,
  ⟨highNodesPart16, Row0115Part16.hi⟩,
  ⟨highNodesPart17, Row0115Part17.hi⟩,
  ⟨highNodesPart18, Row0115Part18.hi⟩,
  ⟨highNodesPart19, Row0115Part19.hi⟩,
  ⟨highNodesPart20, Row0115Part20.hi⟩,
  ⟨highNodesPart21, Row0115Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xbd7de21d751af9a0d16c28a252682bd86456aa6c64194c6154ce4c28cf8803ec1d470fe67cbf32dee7082ecebb50391fe16022791f48e761d68ddfade92a9d3b8c913ad2dd9fc16a427b265cdae62b9202f80714dad90c5f0b265f81837fdd42df7b2c674275b6cdd8c63330fd4b4f405241a65ca8a7f6e501943aedafe425d7d7828dcfecfd523b9a346f03b8d1ee1e0cfc7fe30aeec7475ba6ca2ff2085d2379c5d610fb77e180541dcdf15813784677d4603f16fc1b802fed59dce1b6ea58636f4c4fc0a7abaa4fdb39a50d755525ac2c997b71fd3a5b1ccd096cdde4cc12143d42a2f0856886602ca618824b60f24b09de18109c9d8da392679a93013bfc14291b557406a10e7fdc8d918ae5ba7e7437d36d586711ed3ccde9e7ac2c0f6a28a7af2ed9fe4791ada049ea9253cec4f5790261f47031b86b4bf281802822ef5b2c389f15bcdd39c98ed6dafe746aa1452652b8c22e5ad258ea51e39fed6cd6fa4d4a8a364a7d789c5a09d63c84589cd9d4e0fa666f39e73c500f37aeba6d4a27c253ab260727a6bf91875ef240042e98eeaa71673b479944a0488867c8d028794db9e380b3a5f4ff9ea17b5694b69577 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0115Part00.hi_sum,
    Row0115Part01.hi_sum,
    Row0115Part02.hi_sum,
    Row0115Part03.hi_sum,
    Row0115Part04.hi_sum,
    Row0115Part05.hi_sum,
    Row0115Part06.hi_sum,
    Row0115Part07.hi_sum,
    Row0115Part08.hi_sum,
    Row0115Part09.hi_sum,
    Row0115Part10.hi_sum,
    Row0115Part11.hi_sum,
    Row0115Part12.hi_sum,
    Row0115Part13.hi_sum,
    Row0115Part14.hi_sum,
    Row0115Part15.hi_sum,
    Row0115Part16.hi_sum,
    Row0115Part17.hi_sum,
    Row0115Part18.hi_sum,
    Row0115Part19.hi_sum,
    Row0115Part20.hi_sum,
    Row0115Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (114 : Fin 1000) = true := by
  have hlo : (rowAt (114 : Fin 1000).val).lo = 0xbd7de21d751af9a0d16c28a252682bd86456aa6c64194c6154ce4c28cf8803ec1d470fe67cbf32dee7082ecebb50391fe16022791f48e761d68ddfade92a9d3b8c913ad2dd9fc16a427b265cdae62b9202f80714dad90c5f0b265f81837fdd42df7b2c674275b6cdd8c63330fd4b4f405241a65ca8a7f6e501943aedafe425d7d7828dcfecfd523b9a346f03b8d1ee1e0cfc7fe30aeec7475ba6ca2ff2085d2379c5d610fb77e180541dcdf15813784677d4603f16fc1b802fed59dce1b6ea58636f4c4fc0a7abaa4fdb39a50d755525ac2c997b71fd3a5b1ccd096cdde4cc12143d42a2f0856886602ca618824b60f24b09de18109c9d8da392679a93013bfc14291b557406a10e7fdc8d918ae5ba7e7437d36d586711ed3ccde9e7ac2c0f6a28a7af2ed9fe4791ada049ea9253cec4f5790261f47031b86b4bf281802822ef5b2c389f15bcdd39c98ed6dafe746aa1452652b8c22e5ad258ea51e39fed6cd6fa4d4a8a364a7d789c5a09d63c84589cd9d4e0fa666f39e73c500f37aeba6d4a27c253ab260727a6bf91875ef240042e98eeaa71673b479944a0488867c8d028794db9e380b3a5f4ff9ea17b5694b69572 := by decide +kernel
  have hden : bracketDen (focusAt (114 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xbd7de21d751af9a0d16c28a252682bd86456aa6c64194c6154ce4c28cf8803ec1d470fe67cbf32dee7082ecebb50391fe16022791f48e761d68ddfade92a9d3b8c913ad2dd9fc16a427b265cdae62b9202f80714dad90c5f0b265f81837fdd42df7b2c674275b6cdd8c63330fd4b4f405241a65ca8a7f6e501943aedafe425d7d7828dcfecfd523b9a346f03b8d1ee1e0cfc7fe30aeec7475ba6ca2ff2085d2379c5d610fb77e180541dcdf15813784677d4603f16fc1b802fed59dce1b6ea58636f4c4fc0a7abaa4fdb39a50d755525ac2c997b71fd3a5b1ccd096cdde4cc12143d42a2f0856886602ca618824b60f24b09de18109c9d8da392679a93013bfc14291b557406a10e7fdc8d918ae5ba7e7437d36d586711ed3ccde9e7ac2c0f6a28a7af2ed9fe4791ada049ea9253cec4f5790261f47031b86b4bf281802822ef5b2c389f15bcdd39c98ed6dafe746aa1452652b8c22e5ad258ea51e39fed6cd6fa4d4a8a364a7d789c5a09d63c84589cd9d4e0fa666f39e73c500f37aeba6d4a27c253ab260727a6bf91875ef240042e98eeaa71673b479944a0488867c8d028794db9e380b3a5f4ff9ea17b5694b69572 : ℤ) + 5 = 0xbd7de21d751af9a0d16c28a252682bd86456aa6c64194c6154ce4c28cf8803ec1d470fe67cbf32dee7082ecebb50391fe16022791f48e761d68ddfade92a9d3b8c913ad2dd9fc16a427b265cdae62b9202f80714dad90c5f0b265f81837fdd42df7b2c674275b6cdd8c63330fd4b4f405241a65ca8a7f6e501943aedafe425d7d7828dcfecfd523b9a346f03b8d1ee1e0cfc7fe30aeec7475ba6ca2ff2085d2379c5d610fb77e180541dcdf15813784677d4603f16fc1b802fed59dce1b6ea58636f4c4fc0a7abaa4fdb39a50d755525ac2c997b71fd3a5b1ccd096cdde4cc12143d42a2f0856886602ca618824b60f24b09de18109c9d8da392679a93013bfc14291b557406a10e7fdc8d918ae5ba7e7437d36d586711ed3ccde9e7ac2c0f6a28a7af2ed9fe4791ada049ea9253cec4f5790261f47031b86b4bf281802822ef5b2c389f15bcdd39c98ed6dafe746aa1452652b8c22e5ad258ea51e39fed6cd6fa4d4a8a364a7d789c5a09d63c84589cd9d4e0fa666f39e73c500f37aeba6d4a27c253ab260727a6bf91875ef240042e98eeaa71673b479944a0488867c8d028794db9e380b3a5f4ff9ea17b5694b69577 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0115 :
    betaHardy (catalogLo (114 : Fin 1000)) * betaHardy (catalogHi (114 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
