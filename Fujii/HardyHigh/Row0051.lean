import Fujii.HardyHigh.Row0051Part00
import Fujii.HardyHigh.Row0051Part01
import Fujii.HardyHigh.Row0051Part02
import Fujii.HardyHigh.Row0051Part03
import Fujii.HardyHigh.Row0051Part04
import Fujii.HardyHigh.Row0051Part05
import Fujii.HardyHigh.Row0051Part06
import Fujii.HardyHigh.Row0051Part07
import Fujii.HardyHigh.Row0051Part08
import Fujii.HardyHigh.Row0051Part09
import Fujii.HardyHigh.Row0051Part10
import Fujii.HardyHigh.Row0051Part11
import Fujii.HardyHigh.Row0051Part12
import Fujii.HardyHigh.Row0051Part13
import Fujii.HardyHigh.Row0051Part14
import Fujii.HardyHigh.Row0051Part15
import Fujii.HardyHigh.Row0051Part16
import Fujii.HardyHigh.Row0051Part17
import Fujii.HardyHigh.Row0051Part18
import Fujii.HardyHigh.Row0051Part19
import Fujii.HardyHigh.Row0051Part20
import Fujii.HardyHigh.Row0051Part21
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
  ⟨highNodesPart00, Row0051Part00.lo⟩,
  ⟨highNodesPart01, Row0051Part01.lo⟩,
  ⟨highNodesPart02, Row0051Part02.lo⟩,
  ⟨highNodesPart03, Row0051Part03.lo⟩,
  ⟨highNodesPart04, Row0051Part04.lo⟩,
  ⟨highNodesPart05, Row0051Part05.lo⟩,
  ⟨highNodesPart06, Row0051Part06.lo⟩,
  ⟨highNodesPart07, Row0051Part07.lo⟩,
  ⟨highNodesPart08, Row0051Part08.lo⟩,
  ⟨highNodesPart09, Row0051Part09.lo⟩,
  ⟨highNodesPart10, Row0051Part10.lo⟩,
  ⟨highNodesPart11, Row0051Part11.lo⟩,
  ⟨highNodesPart12, Row0051Part12.lo⟩,
  ⟨highNodesPart13, Row0051Part13.lo⟩,
  ⟨highNodesPart14, Row0051Part14.lo⟩,
  ⟨highNodesPart15, Row0051Part15.lo⟩,
  ⟨highNodesPart16, Row0051Part16.lo⟩,
  ⟨highNodesPart17, Row0051Part17.lo⟩,
  ⟨highNodesPart18, Row0051Part18.lo⟩,
  ⟨highNodesPart19, Row0051Part19.lo⟩,
  ⟨highNodesPart20, Row0051Part20.lo⟩,
  ⟨highNodesPart21, Row0051Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x642287ef5a5749e366d2b2583cc66bb310f826035ac7a4cc9a97b30b63021bac843a3169dd982031e442c63cc64707483d78bcb935aa14e8344faa8a2c1491ff63b185619d47b7db24ee75d7923790caa9908a13379e6bcacaa6a143169d6ce5fac25103c96fe20a66cfa331a9f5e885634f224b09e7e3442c77c40f821a8e245d8f769fdd7e692978b96eda869d0cc98dbfec2e41bb8f1209100c9be48a7e84e427c6979b678f52054e78bacc88cd2f972d29c359075b1f81c77bdc93d2e8f8c694ed9bc1354b1591a862b5c2c1b930380d5c24d7323ba746847f143bd498742a81bad42651999ba0eabc47035a05fb6ebf2cef367b17f313fb4e99b7a47be873984ea156d33358cea685e5ceb905e72dd5bf7b0506cec98cd8831c91343d75bd6d63c48bbc2ea888d02c941f2670c0882a65afdf76b150b50895c7f158759a1c4a955ed48a014791587dcb1de51f9575f706eb280c527a213cca2e8d1f49398f4f99be0275778e8a7ea0be572f599d9c4a7a58ca8234931d9c989703278dfd8afded19ecc1ff4e66a517498602d71f14e6b36347e924daab0e5af23b2110ae35804d99d4e405384ade4d21cd15e97e3a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0051Part00.lo_sum,
    Row0051Part01.lo_sum,
    Row0051Part02.lo_sum,
    Row0051Part03.lo_sum,
    Row0051Part04.lo_sum,
    Row0051Part05.lo_sum,
    Row0051Part06.lo_sum,
    Row0051Part07.lo_sum,
    Row0051Part08.lo_sum,
    Row0051Part09.lo_sum,
    Row0051Part10.lo_sum,
    Row0051Part11.lo_sum,
    Row0051Part12.lo_sum,
    Row0051Part13.lo_sum,
    Row0051Part14.lo_sum,
    Row0051Part15.lo_sum,
    Row0051Part16.lo_sum,
    Row0051Part17.lo_sum,
    Row0051Part18.lo_sum,
    Row0051Part19.lo_sum,
    Row0051Part20.lo_sum,
    Row0051Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0051Part00.hi⟩,
  ⟨highNodesPart01, Row0051Part01.hi⟩,
  ⟨highNodesPart02, Row0051Part02.hi⟩,
  ⟨highNodesPart03, Row0051Part03.hi⟩,
  ⟨highNodesPart04, Row0051Part04.hi⟩,
  ⟨highNodesPart05, Row0051Part05.hi⟩,
  ⟨highNodesPart06, Row0051Part06.hi⟩,
  ⟨highNodesPart07, Row0051Part07.hi⟩,
  ⟨highNodesPart08, Row0051Part08.hi⟩,
  ⟨highNodesPart09, Row0051Part09.hi⟩,
  ⟨highNodesPart10, Row0051Part10.hi⟩,
  ⟨highNodesPart11, Row0051Part11.hi⟩,
  ⟨highNodesPart12, Row0051Part12.hi⟩,
  ⟨highNodesPart13, Row0051Part13.hi⟩,
  ⟨highNodesPart14, Row0051Part14.hi⟩,
  ⟨highNodesPart15, Row0051Part15.hi⟩,
  ⟨highNodesPart16, Row0051Part16.hi⟩,
  ⟨highNodesPart17, Row0051Part17.hi⟩,
  ⟨highNodesPart18, Row0051Part18.hi⟩,
  ⟨highNodesPart19, Row0051Part19.hi⟩,
  ⟨highNodesPart20, Row0051Part20.hi⟩,
  ⟨highNodesPart21, Row0051Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x642287ef5a5749e366d2b2583cc66bb310f826035ac7a4cc9a97b30b63021bac843a3169dd982031e442c63cc64707483d78bcb935aa14e8344faa8a2c1491ff63b185619d47b7db24ee75d7923790caa9908a13379e6bcacaa6a143169d6ce5fac25103c96fe20a66cfa331a9f5e885634f224b09e7e3442c77c40f821a8e245d8f769fdd7e692978b96eda869d0cc98dbfec2e41bb8f1209100c9be48a7e84e427c6979b678f52054e78bacc88cd2f972d29c359075b1f81c77bdc93d2e8f8c694ed9bc1354b1591a862b5c2c1b930380d5c24d7323ba746847f143bd498742a81bad42651999ba0eabc47035a05fb6ebf2cef367b17f313fb4e99b7a47be873984ea156d33358cea685e5ceb905e72dd5bf7b0506cec98cd8831c91343d75bd6d63c48bbc2ea888d02c941f2670c0882a65afdf76b150b50895c7f158759a1c4a955ed48a014791587dcb1de51f9575f706eb280c527a213cca2e8d1f49398f4f99be0275778e8a7ea0be572f599d9c4a7a58ca8234931d9c989703278dfd8afded19ecc1ff4e66a517498602d71f14e6b36347e924daab0e5af23b2110ae35804d99d4e405384ade4d21cd15e97e3f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0051Part00.hi_sum,
    Row0051Part01.hi_sum,
    Row0051Part02.hi_sum,
    Row0051Part03.hi_sum,
    Row0051Part04.hi_sum,
    Row0051Part05.hi_sum,
    Row0051Part06.hi_sum,
    Row0051Part07.hi_sum,
    Row0051Part08.hi_sum,
    Row0051Part09.hi_sum,
    Row0051Part10.hi_sum,
    Row0051Part11.hi_sum,
    Row0051Part12.hi_sum,
    Row0051Part13.hi_sum,
    Row0051Part14.hi_sum,
    Row0051Part15.hi_sum,
    Row0051Part16.hi_sum,
    Row0051Part17.hi_sum,
    Row0051Part18.hi_sum,
    Row0051Part19.hi_sum,
    Row0051Part20.hi_sum,
    Row0051Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (50 : Fin 1000) = true := by
  have hlo : (rowAt (50 : Fin 1000).val).lo = 0x642287ef5a5749e366d2b2583cc66bb310f826035ac7a4cc9a97b30b63021bac843a3169dd982031e442c63cc64707483d78bcb935aa14e8344faa8a2c1491ff63b185619d47b7db24ee75d7923790caa9908a13379e6bcacaa6a143169d6ce5fac25103c96fe20a66cfa331a9f5e885634f224b09e7e3442c77c40f821a8e245d8f769fdd7e692978b96eda869d0cc98dbfec2e41bb8f1209100c9be48a7e84e427c6979b678f52054e78bacc88cd2f972d29c359075b1f81c77bdc93d2e8f8c694ed9bc1354b1591a862b5c2c1b930380d5c24d7323ba746847f143bd498742a81bad42651999ba0eabc47035a05fb6ebf2cef367b17f313fb4e99b7a47be873984ea156d33358cea685e5ceb905e72dd5bf7b0506cec98cd8831c91343d75bd6d63c48bbc2ea888d02c941f2670c0882a65afdf76b150b50895c7f158759a1c4a955ed48a014791587dcb1de51f9575f706eb280c527a213cca2e8d1f49398f4f99be0275778e8a7ea0be572f599d9c4a7a58ca8234931d9c989703278dfd8afded19ecc1ff4e66a517498602d71f14e6b36347e924daab0e5af23b2110ae35804d99d4e405384ade4d21cd15e97e3a := by decide +kernel
  have hden : bracketDen (focusAt (50 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x642287ef5a5749e366d2b2583cc66bb310f826035ac7a4cc9a97b30b63021bac843a3169dd982031e442c63cc64707483d78bcb935aa14e8344faa8a2c1491ff63b185619d47b7db24ee75d7923790caa9908a13379e6bcacaa6a143169d6ce5fac25103c96fe20a66cfa331a9f5e885634f224b09e7e3442c77c40f821a8e245d8f769fdd7e692978b96eda869d0cc98dbfec2e41bb8f1209100c9be48a7e84e427c6979b678f52054e78bacc88cd2f972d29c359075b1f81c77bdc93d2e8f8c694ed9bc1354b1591a862b5c2c1b930380d5c24d7323ba746847f143bd498742a81bad42651999ba0eabc47035a05fb6ebf2cef367b17f313fb4e99b7a47be873984ea156d33358cea685e5ceb905e72dd5bf7b0506cec98cd8831c91343d75bd6d63c48bbc2ea888d02c941f2670c0882a65afdf76b150b50895c7f158759a1c4a955ed48a014791587dcb1de51f9575f706eb280c527a213cca2e8d1f49398f4f99be0275778e8a7ea0be572f599d9c4a7a58ca8234931d9c989703278dfd8afded19ecc1ff4e66a517498602d71f14e6b36347e924daab0e5af23b2110ae35804d99d4e405384ade4d21cd15e97e3a : ℤ) + 5 = 0x642287ef5a5749e366d2b2583cc66bb310f826035ac7a4cc9a97b30b63021bac843a3169dd982031e442c63cc64707483d78bcb935aa14e8344faa8a2c1491ff63b185619d47b7db24ee75d7923790caa9908a13379e6bcacaa6a143169d6ce5fac25103c96fe20a66cfa331a9f5e885634f224b09e7e3442c77c40f821a8e245d8f769fdd7e692978b96eda869d0cc98dbfec2e41bb8f1209100c9be48a7e84e427c6979b678f52054e78bacc88cd2f972d29c359075b1f81c77bdc93d2e8f8c694ed9bc1354b1591a862b5c2c1b930380d5c24d7323ba746847f143bd498742a81bad42651999ba0eabc47035a05fb6ebf2cef367b17f313fb4e99b7a47be873984ea156d33358cea685e5ceb905e72dd5bf7b0506cec98cd8831c91343d75bd6d63c48bbc2ea888d02c941f2670c0882a65afdf76b150b50895c7f158759a1c4a955ed48a014791587dcb1de51f9575f706eb280c527a213cca2e8d1f49398f4f99be0275778e8a7ea0be572f599d9c4a7a58ca8234931d9c989703278dfd8afded19ecc1ff4e66a517498602d71f14e6b36347e924daab0e5af23b2110ae35804d99d4e405384ade4d21cd15e97e3f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0051 :
    betaHardy (catalogLo (50 : Fin 1000)) * betaHardy (catalogHi (50 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
