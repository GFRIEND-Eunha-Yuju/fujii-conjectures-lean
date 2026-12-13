import Fujii.HardyHigh.Row0079Part00
import Fujii.HardyHigh.Row0079Part01
import Fujii.HardyHigh.Row0079Part02
import Fujii.HardyHigh.Row0079Part03
import Fujii.HardyHigh.Row0079Part04
import Fujii.HardyHigh.Row0079Part05
import Fujii.HardyHigh.Row0079Part06
import Fujii.HardyHigh.Row0079Part07
import Fujii.HardyHigh.Row0079Part08
import Fujii.HardyHigh.Row0079Part09
import Fujii.HardyHigh.Row0079Part10
import Fujii.HardyHigh.Row0079Part11
import Fujii.HardyHigh.Row0079Part12
import Fujii.HardyHigh.Row0079Part13
import Fujii.HardyHigh.Row0079Part14
import Fujii.HardyHigh.Row0079Part15
import Fujii.HardyHigh.Row0079Part16
import Fujii.HardyHigh.Row0079Part17
import Fujii.HardyHigh.Row0079Part18
import Fujii.HardyHigh.Row0079Part19
import Fujii.HardyHigh.Row0079Part20
import Fujii.HardyHigh.Row0079Part21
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
  ⟨highNodesPart00, Row0079Part00.lo⟩,
  ⟨highNodesPart01, Row0079Part01.lo⟩,
  ⟨highNodesPart02, Row0079Part02.lo⟩,
  ⟨highNodesPart03, Row0079Part03.lo⟩,
  ⟨highNodesPart04, Row0079Part04.lo⟩,
  ⟨highNodesPart05, Row0079Part05.lo⟩,
  ⟨highNodesPart06, Row0079Part06.lo⟩,
  ⟨highNodesPart07, Row0079Part07.lo⟩,
  ⟨highNodesPart08, Row0079Part08.lo⟩,
  ⟨highNodesPart09, Row0079Part09.lo⟩,
  ⟨highNodesPart10, Row0079Part10.lo⟩,
  ⟨highNodesPart11, Row0079Part11.lo⟩,
  ⟨highNodesPart12, Row0079Part12.lo⟩,
  ⟨highNodesPart13, Row0079Part13.lo⟩,
  ⟨highNodesPart14, Row0079Part14.lo⟩,
  ⟨highNodesPart15, Row0079Part15.lo⟩,
  ⟨highNodesPart16, Row0079Part16.lo⟩,
  ⟨highNodesPart17, Row0079Part17.lo⟩,
  ⟨highNodesPart18, Row0079Part18.lo⟩,
  ⟨highNodesPart19, Row0079Part19.lo⟩,
  ⟨highNodesPart20, Row0079Part20.lo⟩,
  ⟨highNodesPart21, Row0079Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x8d40ee0f669618ab12c11dd169e3134b6f3f375d2b5ed4d826417e04b2693b46f6ee163d27287c808c0dae81f2b30655d978b0349e6f5dd640c5cdb071ff0d064d1163465cc7c02aa2b227a14414224fa09bab49173351201f8f82b77fee408675436ad372d074708af3cb0466e9d20a41b3a385463fcb28dcf8d0fc9945c2c24676d9b939d5e8917f176a44baead807adb3d8b01d64223232c172225a5cf5b60090aa38a3ab0d7aa7c0cb16f4f0f73652f101c5ce4256baafbff298472b58090841b5abc029854bb2b795f7d0c56dc63671fb9962fa20d45d62c6c53b61ff22ccdf07ee9ac578f7f37c10dd3ea2228f2897a3e5f115ca7b374c44180b1fff86b77094734f6b81f5610b8237cf89d605a2f218dc346605cb8365f8d39cf5a6eb1982b717ba41a53d5e81b1d84754e37eadb892aab70bd7a356d4ac6ed044bd83d2a2c4a4714cf0ab0141b4ae61bd389c710223e2bc81f82fc0b0fc9259a8618fab89d6f744ed42292f5cea0060e47f1f51036d421f93b3736c0c7a1805badc9995de0b67af982bfcbb1cedae8911ccfbbb2302dc39ef34e4794b272228d015c3b4024549bc5f1b5ccb89eaf957d150324b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0079Part00.lo_sum,
    Row0079Part01.lo_sum,
    Row0079Part02.lo_sum,
    Row0079Part03.lo_sum,
    Row0079Part04.lo_sum,
    Row0079Part05.lo_sum,
    Row0079Part06.lo_sum,
    Row0079Part07.lo_sum,
    Row0079Part08.lo_sum,
    Row0079Part09.lo_sum,
    Row0079Part10.lo_sum,
    Row0079Part11.lo_sum,
    Row0079Part12.lo_sum,
    Row0079Part13.lo_sum,
    Row0079Part14.lo_sum,
    Row0079Part15.lo_sum,
    Row0079Part16.lo_sum,
    Row0079Part17.lo_sum,
    Row0079Part18.lo_sum,
    Row0079Part19.lo_sum,
    Row0079Part20.lo_sum,
    Row0079Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0079Part00.hi⟩,
  ⟨highNodesPart01, Row0079Part01.hi⟩,
  ⟨highNodesPart02, Row0079Part02.hi⟩,
  ⟨highNodesPart03, Row0079Part03.hi⟩,
  ⟨highNodesPart04, Row0079Part04.hi⟩,
  ⟨highNodesPart05, Row0079Part05.hi⟩,
  ⟨highNodesPart06, Row0079Part06.hi⟩,
  ⟨highNodesPart07, Row0079Part07.hi⟩,
  ⟨highNodesPart08, Row0079Part08.hi⟩,
  ⟨highNodesPart09, Row0079Part09.hi⟩,
  ⟨highNodesPart10, Row0079Part10.hi⟩,
  ⟨highNodesPart11, Row0079Part11.hi⟩,
  ⟨highNodesPart12, Row0079Part12.hi⟩,
  ⟨highNodesPart13, Row0079Part13.hi⟩,
  ⟨highNodesPart14, Row0079Part14.hi⟩,
  ⟨highNodesPart15, Row0079Part15.hi⟩,
  ⟨highNodesPart16, Row0079Part16.hi⟩,
  ⟨highNodesPart17, Row0079Part17.hi⟩,
  ⟨highNodesPart18, Row0079Part18.hi⟩,
  ⟨highNodesPart19, Row0079Part19.hi⟩,
  ⟨highNodesPart20, Row0079Part20.hi⟩,
  ⟨highNodesPart21, Row0079Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x8d40ee0f669618ab12c11dd169e3134b6f3f375d2b5ed4d826417e04b2693b46f6ee163d27287c808c0dae81f2b30655d978b0349e6f5dd640c5cdb071ff0d064d1163465cc7c02aa2b227a14414224fa09bab49173351201f8f82b77fee408675436ad372d074708af3cb0466e9d20a41b3a385463fcb28dcf8d0fc9945c2c24676d9b939d5e8917f176a44baead807adb3d8b01d64223232c172225a5cf5b60090aa38a3ab0d7aa7c0cb16f4f0f73652f101c5ce4256baafbff298472b58090841b5abc029854bb2b795f7d0c56dc63671fb9962fa20d45d62c6c53b61ff22ccdf07ee9ac578f7f37c10dd3ea2228f2897a3e5f115ca7b374c44180b1fff86b77094734f6b81f5610b8237cf89d605a2f218dc346605cb8365f8d39cf5a6eb1982b717ba41a53d5e81b1d84754e37eadb892aab70bd7a356d4ac6ed044bd83d2a2c4a4714cf0ab0141b4ae61bd389c710223e2bc81f82fc0b0fc9259a8618fab89d6f744ed42292f5cea0060e47f1f51036d421f93b3736c0c7a1805badc9995de0b67af982bfcbb1cedae8911ccfbbb2302dc39ef34e4794b272228d015c3b4024549bc5f1b5ccb89eaf957d1503250 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0079Part00.hi_sum,
    Row0079Part01.hi_sum,
    Row0079Part02.hi_sum,
    Row0079Part03.hi_sum,
    Row0079Part04.hi_sum,
    Row0079Part05.hi_sum,
    Row0079Part06.hi_sum,
    Row0079Part07.hi_sum,
    Row0079Part08.hi_sum,
    Row0079Part09.hi_sum,
    Row0079Part10.hi_sum,
    Row0079Part11.hi_sum,
    Row0079Part12.hi_sum,
    Row0079Part13.hi_sum,
    Row0079Part14.hi_sum,
    Row0079Part15.hi_sum,
    Row0079Part16.hi_sum,
    Row0079Part17.hi_sum,
    Row0079Part18.hi_sum,
    Row0079Part19.hi_sum,
    Row0079Part20.hi_sum,
    Row0079Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (78 : Fin 1000) = true := by
  have hlo : (rowAt (78 : Fin 1000).val).lo = 0x8d40ee0f669618ab12c11dd169e3134b6f3f375d2b5ed4d826417e04b2693b46f6ee163d27287c808c0dae81f2b30655d978b0349e6f5dd640c5cdb071ff0d064d1163465cc7c02aa2b227a14414224fa09bab49173351201f8f82b77fee408675436ad372d074708af3cb0466e9d20a41b3a385463fcb28dcf8d0fc9945c2c24676d9b939d5e8917f176a44baead807adb3d8b01d64223232c172225a5cf5b60090aa38a3ab0d7aa7c0cb16f4f0f73652f101c5ce4256baafbff298472b58090841b5abc029854bb2b795f7d0c56dc63671fb9962fa20d45d62c6c53b61ff22ccdf07ee9ac578f7f37c10dd3ea2228f2897a3e5f115ca7b374c44180b1fff86b77094734f6b81f5610b8237cf89d605a2f218dc346605cb8365f8d39cf5a6eb1982b717ba41a53d5e81b1d84754e37eadb892aab70bd7a356d4ac6ed044bd83d2a2c4a4714cf0ab0141b4ae61bd389c710223e2bc81f82fc0b0fc9259a8618fab89d6f744ed42292f5cea0060e47f1f51036d421f93b3736c0c7a1805badc9995de0b67af982bfcbb1cedae8911ccfbbb2302dc39ef34e4794b272228d015c3b4024549bc5f1b5ccb89eaf957d150324b := by decide +kernel
  have hden : bracketDen (focusAt (78 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x8d40ee0f669618ab12c11dd169e3134b6f3f375d2b5ed4d826417e04b2693b46f6ee163d27287c808c0dae81f2b30655d978b0349e6f5dd640c5cdb071ff0d064d1163465cc7c02aa2b227a14414224fa09bab49173351201f8f82b77fee408675436ad372d074708af3cb0466e9d20a41b3a385463fcb28dcf8d0fc9945c2c24676d9b939d5e8917f176a44baead807adb3d8b01d64223232c172225a5cf5b60090aa38a3ab0d7aa7c0cb16f4f0f73652f101c5ce4256baafbff298472b58090841b5abc029854bb2b795f7d0c56dc63671fb9962fa20d45d62c6c53b61ff22ccdf07ee9ac578f7f37c10dd3ea2228f2897a3e5f115ca7b374c44180b1fff86b77094734f6b81f5610b8237cf89d605a2f218dc346605cb8365f8d39cf5a6eb1982b717ba41a53d5e81b1d84754e37eadb892aab70bd7a356d4ac6ed044bd83d2a2c4a4714cf0ab0141b4ae61bd389c710223e2bc81f82fc0b0fc9259a8618fab89d6f744ed42292f5cea0060e47f1f51036d421f93b3736c0c7a1805badc9995de0b67af982bfcbb1cedae8911ccfbbb2302dc39ef34e4794b272228d015c3b4024549bc5f1b5ccb89eaf957d150324b : ℤ) + 5 = 0x8d40ee0f669618ab12c11dd169e3134b6f3f375d2b5ed4d826417e04b2693b46f6ee163d27287c808c0dae81f2b30655d978b0349e6f5dd640c5cdb071ff0d064d1163465cc7c02aa2b227a14414224fa09bab49173351201f8f82b77fee408675436ad372d074708af3cb0466e9d20a41b3a385463fcb28dcf8d0fc9945c2c24676d9b939d5e8917f176a44baead807adb3d8b01d64223232c172225a5cf5b60090aa38a3ab0d7aa7c0cb16f4f0f73652f101c5ce4256baafbff298472b58090841b5abc029854bb2b795f7d0c56dc63671fb9962fa20d45d62c6c53b61ff22ccdf07ee9ac578f7f37c10dd3ea2228f2897a3e5f115ca7b374c44180b1fff86b77094734f6b81f5610b8237cf89d605a2f218dc346605cb8365f8d39cf5a6eb1982b717ba41a53d5e81b1d84754e37eadb892aab70bd7a356d4ac6ed044bd83d2a2c4a4714cf0ab0141b4ae61bd389c710223e2bc81f82fc0b0fc9259a8618fab89d6f744ed42292f5cea0060e47f1f51036d421f93b3736c0c7a1805badc9995de0b67af982bfcbb1cedae8911ccfbbb2302dc39ef34e4794b272228d015c3b4024549bc5f1b5ccb89eaf957d1503250 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0079 :
    betaHardy (catalogLo (78 : Fin 1000)) * betaHardy (catalogHi (78 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
