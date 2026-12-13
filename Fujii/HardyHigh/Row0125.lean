import Fujii.HardyHigh.Row0125Part00
import Fujii.HardyHigh.Row0125Part01
import Fujii.HardyHigh.Row0125Part02
import Fujii.HardyHigh.Row0125Part03
import Fujii.HardyHigh.Row0125Part04
import Fujii.HardyHigh.Row0125Part05
import Fujii.HardyHigh.Row0125Part06
import Fujii.HardyHigh.Row0125Part07
import Fujii.HardyHigh.Row0125Part08
import Fujii.HardyHigh.Row0125Part09
import Fujii.HardyHigh.Row0125Part10
import Fujii.HardyHigh.Row0125Part11
import Fujii.HardyHigh.Row0125Part12
import Fujii.HardyHigh.Row0125Part13
import Fujii.HardyHigh.Row0125Part14
import Fujii.HardyHigh.Row0125Part15
import Fujii.HardyHigh.Row0125Part16
import Fujii.HardyHigh.Row0125Part17
import Fujii.HardyHigh.Row0125Part18
import Fujii.HardyHigh.Row0125Part19
import Fujii.HardyHigh.Row0125Part20
import Fujii.HardyHigh.Row0125Part21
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
  ⟨highNodesPart00, Row0125Part00.lo⟩,
  ⟨highNodesPart01, Row0125Part01.lo⟩,
  ⟨highNodesPart02, Row0125Part02.lo⟩,
  ⟨highNodesPart03, Row0125Part03.lo⟩,
  ⟨highNodesPart04, Row0125Part04.lo⟩,
  ⟨highNodesPart05, Row0125Part05.lo⟩,
  ⟨highNodesPart06, Row0125Part06.lo⟩,
  ⟨highNodesPart07, Row0125Part07.lo⟩,
  ⟨highNodesPart08, Row0125Part08.lo⟩,
  ⟨highNodesPart09, Row0125Part09.lo⟩,
  ⟨highNodesPart10, Row0125Part10.lo⟩,
  ⟨highNodesPart11, Row0125Part11.lo⟩,
  ⟨highNodesPart12, Row0125Part12.lo⟩,
  ⟨highNodesPart13, Row0125Part13.lo⟩,
  ⟨highNodesPart14, Row0125Part14.lo⟩,
  ⟨highNodesPart15, Row0125Part15.lo⟩,
  ⟨highNodesPart16, Row0125Part16.lo⟩,
  ⟨highNodesPart17, Row0125Part17.lo⟩,
  ⟨highNodesPart18, Row0125Part18.lo⟩,
  ⟨highNodesPart19, Row0125Part19.lo⟩,
  ⟨highNodesPart20, Row0125Part20.lo⟩,
  ⟨highNodesPart21, Row0125Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xca42b53d5295815a1f2e1bbbcf3d68b8cb6e41bf526f45b4d61faf43ca1b31eb15ec7970fe607751506d5e53b7102835ab5d3320bf57e93621e6afa64d23cd9e78f83d229a41f0ebee6ec2c12b4a6117984a978b1017c42fcf27e0ebd375b7fbb60033605e78e289aff9621bc51316cc0c78f3e190eedcad7a81403a5d2ce218ad179aabc8b4b6c2ca4ab0f14cad592404021e8806cac5a1bd5809b8db8d7172d00fbc28560071304c2d5c58ace542f8b2990e3dd6b80219097d12fd37783b786f1a9187d7a7015e113cbce20dd3ab63257bacf6b254e162e02251970ef929923c936e04618ae30781bc03fa8315fd236a8232954b078dbdb16c5ff245593ab5040bb2bf3f0d74485651625fc6d72a6201bc8a9d0daa490b3bef026e363608aed9988f8764b9660b0af5b8dc220ca10ac554c5df9d9d7193e4ac7e53e9b955e3962fbebc229bf5adf79d1a11a30538cfca6def5a46b6ace77f2eb5c9fbc2d49b15bb784029f16cd13c8245bc69100cf1b1771fcb1812e9f0997dcf950b67176f55c0c84104d9affc7a74a3e850063d3a4b6a1b53f7cfdbb0e2f40624d7d9968a0623a24e2b1338815b2cd7087056130af9 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0125Part00.lo_sum,
    Row0125Part01.lo_sum,
    Row0125Part02.lo_sum,
    Row0125Part03.lo_sum,
    Row0125Part04.lo_sum,
    Row0125Part05.lo_sum,
    Row0125Part06.lo_sum,
    Row0125Part07.lo_sum,
    Row0125Part08.lo_sum,
    Row0125Part09.lo_sum,
    Row0125Part10.lo_sum,
    Row0125Part11.lo_sum,
    Row0125Part12.lo_sum,
    Row0125Part13.lo_sum,
    Row0125Part14.lo_sum,
    Row0125Part15.lo_sum,
    Row0125Part16.lo_sum,
    Row0125Part17.lo_sum,
    Row0125Part18.lo_sum,
    Row0125Part19.lo_sum,
    Row0125Part20.lo_sum,
    Row0125Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0125Part00.hi⟩,
  ⟨highNodesPart01, Row0125Part01.hi⟩,
  ⟨highNodesPart02, Row0125Part02.hi⟩,
  ⟨highNodesPart03, Row0125Part03.hi⟩,
  ⟨highNodesPart04, Row0125Part04.hi⟩,
  ⟨highNodesPart05, Row0125Part05.hi⟩,
  ⟨highNodesPart06, Row0125Part06.hi⟩,
  ⟨highNodesPart07, Row0125Part07.hi⟩,
  ⟨highNodesPart08, Row0125Part08.hi⟩,
  ⟨highNodesPart09, Row0125Part09.hi⟩,
  ⟨highNodesPart10, Row0125Part10.hi⟩,
  ⟨highNodesPart11, Row0125Part11.hi⟩,
  ⟨highNodesPart12, Row0125Part12.hi⟩,
  ⟨highNodesPart13, Row0125Part13.hi⟩,
  ⟨highNodesPart14, Row0125Part14.hi⟩,
  ⟨highNodesPart15, Row0125Part15.hi⟩,
  ⟨highNodesPart16, Row0125Part16.hi⟩,
  ⟨highNodesPart17, Row0125Part17.hi⟩,
  ⟨highNodesPart18, Row0125Part18.hi⟩,
  ⟨highNodesPart19, Row0125Part19.hi⟩,
  ⟨highNodesPart20, Row0125Part20.hi⟩,
  ⟨highNodesPart21, Row0125Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xca42b53d5295815a1f2e1bbbcf3d68b8cb6e41bf526f45b4d61faf43ca1b31eb15ec7970fe607751506d5e53b7102835ab5d3320bf57e93621e6afa64d23cd9e78f83d229a41f0ebee6ec2c12b4a6117984a978b1017c42fcf27e0ebd375b7fbb60033605e78e289aff9621bc51316cc0c78f3e190eedcad7a81403a5d2ce218ad179aabc8b4b6c2ca4ab0f14cad592404021e8806cac5a1bd5809b8db8d7172d00fbc28560071304c2d5c58ace542f8b2990e3dd6b80219097d12fd37783b786f1a9187d7a7015e113cbce20dd3ab63257bacf6b254e162e02251970ef929923c936e04618ae30781bc03fa8315fd236a8232954b078dbdb16c5ff245593ab5040bb2bf3f0d74485651625fc6d72a6201bc8a9d0daa490b3bef026e363608aed9988f8764b9660b0af5b8dc220ca10ac554c5df9d9d7193e4ac7e53e9b955e3962fbebc229bf5adf79d1a11a30538cfca6def5a46b6ace77f2eb5c9fbc2d49b15bb784029f16cd13c8245bc69100cf1b1771fcb1812e9f0997dcf950b67176f55c0c84104d9affc7a74a3e850063d3a4b6a1b53f7cfdbb0e2f40624d7d9968a0623a24e2b1338815b2cd7087056130afe (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0125Part00.hi_sum,
    Row0125Part01.hi_sum,
    Row0125Part02.hi_sum,
    Row0125Part03.hi_sum,
    Row0125Part04.hi_sum,
    Row0125Part05.hi_sum,
    Row0125Part06.hi_sum,
    Row0125Part07.hi_sum,
    Row0125Part08.hi_sum,
    Row0125Part09.hi_sum,
    Row0125Part10.hi_sum,
    Row0125Part11.hi_sum,
    Row0125Part12.hi_sum,
    Row0125Part13.hi_sum,
    Row0125Part14.hi_sum,
    Row0125Part15.hi_sum,
    Row0125Part16.hi_sum,
    Row0125Part17.hi_sum,
    Row0125Part18.hi_sum,
    Row0125Part19.hi_sum,
    Row0125Part20.hi_sum,
    Row0125Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (124 : Fin 1000) = true := by
  have hlo : (rowAt (124 : Fin 1000).val).lo = 0xca42b53d5295815a1f2e1bbbcf3d68b8cb6e41bf526f45b4d61faf43ca1b31eb15ec7970fe607751506d5e53b7102835ab5d3320bf57e93621e6afa64d23cd9e78f83d229a41f0ebee6ec2c12b4a6117984a978b1017c42fcf27e0ebd375b7fbb60033605e78e289aff9621bc51316cc0c78f3e190eedcad7a81403a5d2ce218ad179aabc8b4b6c2ca4ab0f14cad592404021e8806cac5a1bd5809b8db8d7172d00fbc28560071304c2d5c58ace542f8b2990e3dd6b80219097d12fd37783b786f1a9187d7a7015e113cbce20dd3ab63257bacf6b254e162e02251970ef929923c936e04618ae30781bc03fa8315fd236a8232954b078dbdb16c5ff245593ab5040bb2bf3f0d74485651625fc6d72a6201bc8a9d0daa490b3bef026e363608aed9988f8764b9660b0af5b8dc220ca10ac554c5df9d9d7193e4ac7e53e9b955e3962fbebc229bf5adf79d1a11a30538cfca6def5a46b6ace77f2eb5c9fbc2d49b15bb784029f16cd13c8245bc69100cf1b1771fcb1812e9f0997dcf950b67176f55c0c84104d9affc7a74a3e850063d3a4b6a1b53f7cfdbb0e2f40624d7d9968a0623a24e2b1338815b2cd7087056130af9 := by decide +kernel
  have hden : bracketDen (focusAt (124 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xca42b53d5295815a1f2e1bbbcf3d68b8cb6e41bf526f45b4d61faf43ca1b31eb15ec7970fe607751506d5e53b7102835ab5d3320bf57e93621e6afa64d23cd9e78f83d229a41f0ebee6ec2c12b4a6117984a978b1017c42fcf27e0ebd375b7fbb60033605e78e289aff9621bc51316cc0c78f3e190eedcad7a81403a5d2ce218ad179aabc8b4b6c2ca4ab0f14cad592404021e8806cac5a1bd5809b8db8d7172d00fbc28560071304c2d5c58ace542f8b2990e3dd6b80219097d12fd37783b786f1a9187d7a7015e113cbce20dd3ab63257bacf6b254e162e02251970ef929923c936e04618ae30781bc03fa8315fd236a8232954b078dbdb16c5ff245593ab5040bb2bf3f0d74485651625fc6d72a6201bc8a9d0daa490b3bef026e363608aed9988f8764b9660b0af5b8dc220ca10ac554c5df9d9d7193e4ac7e53e9b955e3962fbebc229bf5adf79d1a11a30538cfca6def5a46b6ace77f2eb5c9fbc2d49b15bb784029f16cd13c8245bc69100cf1b1771fcb1812e9f0997dcf950b67176f55c0c84104d9affc7a74a3e850063d3a4b6a1b53f7cfdbb0e2f40624d7d9968a0623a24e2b1338815b2cd7087056130af9 : ℤ) + 5 = 0xca42b53d5295815a1f2e1bbbcf3d68b8cb6e41bf526f45b4d61faf43ca1b31eb15ec7970fe607751506d5e53b7102835ab5d3320bf57e93621e6afa64d23cd9e78f83d229a41f0ebee6ec2c12b4a6117984a978b1017c42fcf27e0ebd375b7fbb60033605e78e289aff9621bc51316cc0c78f3e190eedcad7a81403a5d2ce218ad179aabc8b4b6c2ca4ab0f14cad592404021e8806cac5a1bd5809b8db8d7172d00fbc28560071304c2d5c58ace542f8b2990e3dd6b80219097d12fd37783b786f1a9187d7a7015e113cbce20dd3ab63257bacf6b254e162e02251970ef929923c936e04618ae30781bc03fa8315fd236a8232954b078dbdb16c5ff245593ab5040bb2bf3f0d74485651625fc6d72a6201bc8a9d0daa490b3bef026e363608aed9988f8764b9660b0af5b8dc220ca10ac554c5df9d9d7193e4ac7e53e9b955e3962fbebc229bf5adf79d1a11a30538cfca6def5a46b6ace77f2eb5c9fbc2d49b15bb784029f16cd13c8245bc69100cf1b1771fcb1812e9f0997dcf950b67176f55c0c84104d9affc7a74a3e850063d3a4b6a1b53f7cfdbb0e2f40624d7d9968a0623a24e2b1338815b2cd7087056130afe by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0125 :
    betaHardy (catalogLo (124 : Fin 1000)) * betaHardy (catalogHi (124 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
