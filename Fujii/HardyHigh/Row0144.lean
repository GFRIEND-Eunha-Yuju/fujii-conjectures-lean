import Fujii.HardyHigh.Row0144Part00
import Fujii.HardyHigh.Row0144Part01
import Fujii.HardyHigh.Row0144Part02
import Fujii.HardyHigh.Row0144Part03
import Fujii.HardyHigh.Row0144Part04
import Fujii.HardyHigh.Row0144Part05
import Fujii.HardyHigh.Row0144Part06
import Fujii.HardyHigh.Row0144Part07
import Fujii.HardyHigh.Row0144Part08
import Fujii.HardyHigh.Row0144Part09
import Fujii.HardyHigh.Row0144Part10
import Fujii.HardyHigh.Row0144Part11
import Fujii.HardyHigh.Row0144Part12
import Fujii.HardyHigh.Row0144Part13
import Fujii.HardyHigh.Row0144Part14
import Fujii.HardyHigh.Row0144Part15
import Fujii.HardyHigh.Row0144Part16
import Fujii.HardyHigh.Row0144Part17
import Fujii.HardyHigh.Row0144Part18
import Fujii.HardyHigh.Row0144Part19
import Fujii.HardyHigh.Row0144Part20
import Fujii.HardyHigh.Row0144Part21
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
  ⟨highNodesPart00, Row0144Part00.lo⟩,
  ⟨highNodesPart01, Row0144Part01.lo⟩,
  ⟨highNodesPart02, Row0144Part02.lo⟩,
  ⟨highNodesPart03, Row0144Part03.lo⟩,
  ⟨highNodesPart04, Row0144Part04.lo⟩,
  ⟨highNodesPart05, Row0144Part05.lo⟩,
  ⟨highNodesPart06, Row0144Part06.lo⟩,
  ⟨highNodesPart07, Row0144Part07.lo⟩,
  ⟨highNodesPart08, Row0144Part08.lo⟩,
  ⟨highNodesPart09, Row0144Part09.lo⟩,
  ⟨highNodesPart10, Row0144Part10.lo⟩,
  ⟨highNodesPart11, Row0144Part11.lo⟩,
  ⟨highNodesPart12, Row0144Part12.lo⟩,
  ⟨highNodesPart13, Row0144Part13.lo⟩,
  ⟨highNodesPart14, Row0144Part14.lo⟩,
  ⟨highNodesPart15, Row0144Part15.lo⟩,
  ⟨highNodesPart16, Row0144Part16.lo⟩,
  ⟨highNodesPart17, Row0144Part17.lo⟩,
  ⟨highNodesPart18, Row0144Part18.lo⟩,
  ⟨highNodesPart19, Row0144Part19.lo⟩,
  ⟨highNodesPart20, Row0144Part20.lo⟩,
  ⟨highNodesPart21, Row0144Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe2fcf9ebb7db1cf4e3096ff1333287664af461a0948d615135138df0b291f171c2b6a1db1cea919c032d092693311259b5bddb0101a681852932257f34e5ae5231f0b1f6fa7a995a5e766d1d0530baa3b301348398bf2540126d3e1e35a9254e3cb13814931527a6f311f699a4da424d77ef37800901d30823c332f7b7c78742cc0669ee8bd944409073824923960bd6866d7f450558feee273af542587f88cfb9d9638be238edffeeed7463c6e9a0e66af82d34642c4e9b2491bf5e326f7a94c954bb3500b1cfa6f27dd14bbf2b385956920e601d3b1d264fde563965ef218ddc439753b90664daea49a84ee09480de3f9269bdb3766b2678424031825e5d4a7c48c16e17f8f40b684fab40c578c471d00d7dfba30c32cc17d6638e97493365fc49a1017914f4baf29be92a55e3036a2eff7d2a81e49ad9ba6235117f53e4f2228bb30550c015d5a5c26940e23684178b8f4af8bb89e75835be5e2e46af222eb25cc5304a667a23211cac8364cc59fa0d8dde71f0dc246ab51d875c50ad3498a7b56e867f2c47bf83ad8f7dfc4c01193ea451af04dac24a93749e39b86eb6779ab2703b98142336415fdc229f3b168cf0 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0144Part00.lo_sum,
    Row0144Part01.lo_sum,
    Row0144Part02.lo_sum,
    Row0144Part03.lo_sum,
    Row0144Part04.lo_sum,
    Row0144Part05.lo_sum,
    Row0144Part06.lo_sum,
    Row0144Part07.lo_sum,
    Row0144Part08.lo_sum,
    Row0144Part09.lo_sum,
    Row0144Part10.lo_sum,
    Row0144Part11.lo_sum,
    Row0144Part12.lo_sum,
    Row0144Part13.lo_sum,
    Row0144Part14.lo_sum,
    Row0144Part15.lo_sum,
    Row0144Part16.lo_sum,
    Row0144Part17.lo_sum,
    Row0144Part18.lo_sum,
    Row0144Part19.lo_sum,
    Row0144Part20.lo_sum,
    Row0144Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0144Part00.hi⟩,
  ⟨highNodesPart01, Row0144Part01.hi⟩,
  ⟨highNodesPart02, Row0144Part02.hi⟩,
  ⟨highNodesPart03, Row0144Part03.hi⟩,
  ⟨highNodesPart04, Row0144Part04.hi⟩,
  ⟨highNodesPart05, Row0144Part05.hi⟩,
  ⟨highNodesPart06, Row0144Part06.hi⟩,
  ⟨highNodesPart07, Row0144Part07.hi⟩,
  ⟨highNodesPart08, Row0144Part08.hi⟩,
  ⟨highNodesPart09, Row0144Part09.hi⟩,
  ⟨highNodesPart10, Row0144Part10.hi⟩,
  ⟨highNodesPart11, Row0144Part11.hi⟩,
  ⟨highNodesPart12, Row0144Part12.hi⟩,
  ⟨highNodesPart13, Row0144Part13.hi⟩,
  ⟨highNodesPart14, Row0144Part14.hi⟩,
  ⟨highNodesPart15, Row0144Part15.hi⟩,
  ⟨highNodesPart16, Row0144Part16.hi⟩,
  ⟨highNodesPart17, Row0144Part17.hi⟩,
  ⟨highNodesPart18, Row0144Part18.hi⟩,
  ⟨highNodesPart19, Row0144Part19.hi⟩,
  ⟨highNodesPart20, Row0144Part20.hi⟩,
  ⟨highNodesPart21, Row0144Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe2fcf9ebb7db1cf4e3096ff1333287664af461a0948d615135138df0b291f171c2b6a1db1cea919c032d092693311259b5bddb0101a681852932257f34e5ae5231f0b1f6fa7a995a5e766d1d0530baa3b301348398bf2540126d3e1e35a9254e3cb13814931527a6f311f699a4da424d77ef37800901d30823c332f7b7c78742cc0669ee8bd944409073824923960bd6866d7f450558feee273af542587f88cfb9d9638be238edffeeed7463c6e9a0e66af82d34642c4e9b2491bf5e326f7a94c954bb3500b1cfa6f27dd14bbf2b385956920e601d3b1d264fde563965ef218ddc439753b90664daea49a84ee09480de3f9269bdb3766b2678424031825e5d4a7c48c16e17f8f40b684fab40c578c471d00d7dfba30c32cc17d6638e97493365fc49a1017914f4baf29be92a55e3036a2eff7d2a81e49ad9ba6235117f53e4f2228bb30550c015d5a5c26940e23684178b8f4af8bb89e75835be5e2e46af222eb25cc5304a667a23211cac8364cc59fa0d8dde71f0dc246ab51d875c50ad3498a7b56e867f2c47bf83ad8f7dfc4c01193ea451af04dac24a93749e39b86eb6779ab2703b98142336415fdc229f3b168cf5 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0144Part00.hi_sum,
    Row0144Part01.hi_sum,
    Row0144Part02.hi_sum,
    Row0144Part03.hi_sum,
    Row0144Part04.hi_sum,
    Row0144Part05.hi_sum,
    Row0144Part06.hi_sum,
    Row0144Part07.hi_sum,
    Row0144Part08.hi_sum,
    Row0144Part09.hi_sum,
    Row0144Part10.hi_sum,
    Row0144Part11.hi_sum,
    Row0144Part12.hi_sum,
    Row0144Part13.hi_sum,
    Row0144Part14.hi_sum,
    Row0144Part15.hi_sum,
    Row0144Part16.hi_sum,
    Row0144Part17.hi_sum,
    Row0144Part18.hi_sum,
    Row0144Part19.hi_sum,
    Row0144Part20.hi_sum,
    Row0144Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (143 : Fin 1000) = true := by
  have hlo : (rowAt (143 : Fin 1000).val).lo = 0xe2fcf9ebb7db1cf4e3096ff1333287664af461a0948d615135138df0b291f171c2b6a1db1cea919c032d092693311259b5bddb0101a681852932257f34e5ae5231f0b1f6fa7a995a5e766d1d0530baa3b301348398bf2540126d3e1e35a9254e3cb13814931527a6f311f699a4da424d77ef37800901d30823c332f7b7c78742cc0669ee8bd944409073824923960bd6866d7f450558feee273af542587f88cfb9d9638be238edffeeed7463c6e9a0e66af82d34642c4e9b2491bf5e326f7a94c954bb3500b1cfa6f27dd14bbf2b385956920e601d3b1d264fde563965ef218ddc439753b90664daea49a84ee09480de3f9269bdb3766b2678424031825e5d4a7c48c16e17f8f40b684fab40c578c471d00d7dfba30c32cc17d6638e97493365fc49a1017914f4baf29be92a55e3036a2eff7d2a81e49ad9ba6235117f53e4f2228bb30550c015d5a5c26940e23684178b8f4af8bb89e75835be5e2e46af222eb25cc5304a667a23211cac8364cc59fa0d8dde71f0dc246ab51d875c50ad3498a7b56e867f2c47bf83ad8f7dfc4c01193ea451af04dac24a93749e39b86eb6779ab2703b98142336415fdc229f3b168cf0 := by decide +kernel
  have hden : bracketDen (focusAt (143 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe2fcf9ebb7db1cf4e3096ff1333287664af461a0948d615135138df0b291f171c2b6a1db1cea919c032d092693311259b5bddb0101a681852932257f34e5ae5231f0b1f6fa7a995a5e766d1d0530baa3b301348398bf2540126d3e1e35a9254e3cb13814931527a6f311f699a4da424d77ef37800901d30823c332f7b7c78742cc0669ee8bd944409073824923960bd6866d7f450558feee273af542587f88cfb9d9638be238edffeeed7463c6e9a0e66af82d34642c4e9b2491bf5e326f7a94c954bb3500b1cfa6f27dd14bbf2b385956920e601d3b1d264fde563965ef218ddc439753b90664daea49a84ee09480de3f9269bdb3766b2678424031825e5d4a7c48c16e17f8f40b684fab40c578c471d00d7dfba30c32cc17d6638e97493365fc49a1017914f4baf29be92a55e3036a2eff7d2a81e49ad9ba6235117f53e4f2228bb30550c015d5a5c26940e23684178b8f4af8bb89e75835be5e2e46af222eb25cc5304a667a23211cac8364cc59fa0d8dde71f0dc246ab51d875c50ad3498a7b56e867f2c47bf83ad8f7dfc4c01193ea451af04dac24a93749e39b86eb6779ab2703b98142336415fdc229f3b168cf0 : ℤ) + 5 = 0xe2fcf9ebb7db1cf4e3096ff1333287664af461a0948d615135138df0b291f171c2b6a1db1cea919c032d092693311259b5bddb0101a681852932257f34e5ae5231f0b1f6fa7a995a5e766d1d0530baa3b301348398bf2540126d3e1e35a9254e3cb13814931527a6f311f699a4da424d77ef37800901d30823c332f7b7c78742cc0669ee8bd944409073824923960bd6866d7f450558feee273af542587f88cfb9d9638be238edffeeed7463c6e9a0e66af82d34642c4e9b2491bf5e326f7a94c954bb3500b1cfa6f27dd14bbf2b385956920e601d3b1d264fde563965ef218ddc439753b90664daea49a84ee09480de3f9269bdb3766b2678424031825e5d4a7c48c16e17f8f40b684fab40c578c471d00d7dfba30c32cc17d6638e97493365fc49a1017914f4baf29be92a55e3036a2eff7d2a81e49ad9ba6235117f53e4f2228bb30550c015d5a5c26940e23684178b8f4af8bb89e75835be5e2e46af222eb25cc5304a667a23211cac8364cc59fa0d8dde71f0dc246ab51d875c50ad3498a7b56e867f2c47bf83ad8f7dfc4c01193ea451af04dac24a93749e39b86eb6779ab2703b98142336415fdc229f3b168cf5 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0144 :
    betaHardy (catalogLo (143 : Fin 1000)) * betaHardy (catalogHi (143 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
