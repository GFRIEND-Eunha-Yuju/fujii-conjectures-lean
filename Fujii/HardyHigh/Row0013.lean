import Fujii.HardyHigh.Row0013Part00
import Fujii.HardyHigh.Row0013Part01
import Fujii.HardyHigh.Row0013Part02
import Fujii.HardyHigh.Row0013Part03
import Fujii.HardyHigh.Row0013Part04
import Fujii.HardyHigh.Row0013Part05
import Fujii.HardyHigh.Row0013Part06
import Fujii.HardyHigh.Row0013Part07
import Fujii.HardyHigh.Row0013Part08
import Fujii.HardyHigh.Row0013Part09
import Fujii.HardyHigh.Row0013Part10
import Fujii.HardyHigh.Row0013Part11
import Fujii.HardyHigh.Row0013Part12
import Fujii.HardyHigh.Row0013Part13
import Fujii.HardyHigh.Row0013Part14
import Fujii.HardyHigh.Row0013Part15
import Fujii.HardyHigh.Row0013Part16
import Fujii.HardyHigh.Row0013Part17
import Fujii.HardyHigh.Row0013Part18
import Fujii.HardyHigh.Row0013Part19
import Fujii.HardyHigh.Row0013Part20
import Fujii.HardyHigh.Row0013Part21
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
  ⟨highNodesPart00, Row0013Part00.lo⟩,
  ⟨highNodesPart01, Row0013Part01.lo⟩,
  ⟨highNodesPart02, Row0013Part02.lo⟩,
  ⟨highNodesPart03, Row0013Part03.lo⟩,
  ⟨highNodesPart04, Row0013Part04.lo⟩,
  ⟨highNodesPart05, Row0013Part05.lo⟩,
  ⟨highNodesPart06, Row0013Part06.lo⟩,
  ⟨highNodesPart07, Row0013Part07.lo⟩,
  ⟨highNodesPart08, Row0013Part08.lo⟩,
  ⟨highNodesPart09, Row0013Part09.lo⟩,
  ⟨highNodesPart10, Row0013Part10.lo⟩,
  ⟨highNodesPart11, Row0013Part11.lo⟩,
  ⟨highNodesPart12, Row0013Part12.lo⟩,
  ⟨highNodesPart13, Row0013Part13.lo⟩,
  ⟨highNodesPart14, Row0013Part14.lo⟩,
  ⟨highNodesPart15, Row0013Part15.lo⟩,
  ⟨highNodesPart16, Row0013Part16.lo⟩,
  ⟨highNodesPart17, Row0013Part17.lo⟩,
  ⟨highNodesPart18, Row0013Part18.lo⟩,
  ⟨highNodesPart19, Row0013Part19.lo⟩,
  ⟨highNodesPart20, Row0013Part20.lo⟩,
  ⟨highNodesPart21, Row0013Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x242493d04fa6439399603649e1e2c5778b3d203aa9ccda597aa925c66d89b47fc47b839a477ee1b6256a81fcb1d1e4564b60f5ca979422f7adba5d232de4a039440f4340f945caf6999defa34f592459150baa5a813f2d5ccd702cecb40eb165c90e511005d5bfc3bb37c63ab1c0755267d6375c4895483db81b1ef7a40a7b124b867587066e643dc155b99077b8ea3bfa046300d6e80045a20c9ec6a3d25370285a6dfac387ae688f7dea3e4fb9c52f10a202ec7beca7dce8d1d4044ac3e92617264d30e99a4903dfadeccb622c94e7ec32c60eae2bb1b1788dd78a1b6d43620edd3662a6c7b2cdab2ea77253b54fb88a840fe53e84340b66fb11b43ca181e5ec5a02244d2c06c3b354174c468f15b6dc5218ffe7d47bb35bdeb77d86679cf08f755b49bd598f8b53be5fe4abc849e3a0f1b9f2cbdb7377b275cc80a34ccd4ab4a4b75ad9fb6c2237b952e7d714930dac36fdb1f1a308228d5460c5e65726f291b7b90f21e0a7eca9bb2bbedce0c721e3f788bf31371d82ee87bb4c8cc462659561de115b44b3cc78a5e9052da76cb8867c9055b32aef0e765dfca3acb9857899be3a8a582d584a10354aa12beb925b35 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0013Part00.lo_sum,
    Row0013Part01.lo_sum,
    Row0013Part02.lo_sum,
    Row0013Part03.lo_sum,
    Row0013Part04.lo_sum,
    Row0013Part05.lo_sum,
    Row0013Part06.lo_sum,
    Row0013Part07.lo_sum,
    Row0013Part08.lo_sum,
    Row0013Part09.lo_sum,
    Row0013Part10.lo_sum,
    Row0013Part11.lo_sum,
    Row0013Part12.lo_sum,
    Row0013Part13.lo_sum,
    Row0013Part14.lo_sum,
    Row0013Part15.lo_sum,
    Row0013Part16.lo_sum,
    Row0013Part17.lo_sum,
    Row0013Part18.lo_sum,
    Row0013Part19.lo_sum,
    Row0013Part20.lo_sum,
    Row0013Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0013Part00.hi⟩,
  ⟨highNodesPart01, Row0013Part01.hi⟩,
  ⟨highNodesPart02, Row0013Part02.hi⟩,
  ⟨highNodesPart03, Row0013Part03.hi⟩,
  ⟨highNodesPart04, Row0013Part04.hi⟩,
  ⟨highNodesPart05, Row0013Part05.hi⟩,
  ⟨highNodesPart06, Row0013Part06.hi⟩,
  ⟨highNodesPart07, Row0013Part07.hi⟩,
  ⟨highNodesPart08, Row0013Part08.hi⟩,
  ⟨highNodesPart09, Row0013Part09.hi⟩,
  ⟨highNodesPart10, Row0013Part10.hi⟩,
  ⟨highNodesPart11, Row0013Part11.hi⟩,
  ⟨highNodesPart12, Row0013Part12.hi⟩,
  ⟨highNodesPart13, Row0013Part13.hi⟩,
  ⟨highNodesPart14, Row0013Part14.hi⟩,
  ⟨highNodesPart15, Row0013Part15.hi⟩,
  ⟨highNodesPart16, Row0013Part16.hi⟩,
  ⟨highNodesPart17, Row0013Part17.hi⟩,
  ⟨highNodesPart18, Row0013Part18.hi⟩,
  ⟨highNodesPart19, Row0013Part19.hi⟩,
  ⟨highNodesPart20, Row0013Part20.hi⟩,
  ⟨highNodesPart21, Row0013Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x242493d04fa6439399603649e1e2c5778b3d203aa9ccda597aa925c66d89b47fc47b839a477ee1b6256a81fcb1d1e4564b60f5ca979422f7adba5d232de4a039440f4340f945caf6999defa34f592459150baa5a813f2d5ccd702cecb40eb165c90e511005d5bfc3bb37c63ab1c0755267d6375c4895483db81b1ef7a40a7b124b867587066e643dc155b99077b8ea3bfa046300d6e80045a20c9ec6a3d25370285a6dfac387ae688f7dea3e4fb9c52f10a202ec7beca7dce8d1d4044ac3e92617264d30e99a4903dfadeccb622c94e7ec32c60eae2bb1b1788dd78a1b6d43620edd3662a6c7b2cdab2ea77253b54fb88a840fe53e84340b66fb11b43ca181e5ec5a02244d2c06c3b354174c468f15b6dc5218ffe7d47bb35bdeb77d86679cf08f755b49bd598f8b53be5fe4abc849e3a0f1b9f2cbdb7377b275cc80a34ccd4ab4a4b75ad9fb6c2237b952e7d714930dac36fdb1f1a308228d5460c5e65726f291b7b90f21e0a7eca9bb2bbedce0c721e3f788bf31371d82ee87bb4c8cc462659561de115b44b3cc78a5e9052da76cb8867c9055b32aef0e765dfca3acb9857899be3a8a582d584a10354aa12beb925b3a (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0013Part00.hi_sum,
    Row0013Part01.hi_sum,
    Row0013Part02.hi_sum,
    Row0013Part03.hi_sum,
    Row0013Part04.hi_sum,
    Row0013Part05.hi_sum,
    Row0013Part06.hi_sum,
    Row0013Part07.hi_sum,
    Row0013Part08.hi_sum,
    Row0013Part09.hi_sum,
    Row0013Part10.hi_sum,
    Row0013Part11.hi_sum,
    Row0013Part12.hi_sum,
    Row0013Part13.hi_sum,
    Row0013Part14.hi_sum,
    Row0013Part15.hi_sum,
    Row0013Part16.hi_sum,
    Row0013Part17.hi_sum,
    Row0013Part18.hi_sum,
    Row0013Part19.hi_sum,
    Row0013Part20.hi_sum,
    Row0013Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (12 : Fin 1000) = true := by
  have hlo : (rowAt (12 : Fin 1000).val).lo = 0x242493d04fa6439399603649e1e2c5778b3d203aa9ccda597aa925c66d89b47fc47b839a477ee1b6256a81fcb1d1e4564b60f5ca979422f7adba5d232de4a039440f4340f945caf6999defa34f592459150baa5a813f2d5ccd702cecb40eb165c90e511005d5bfc3bb37c63ab1c0755267d6375c4895483db81b1ef7a40a7b124b867587066e643dc155b99077b8ea3bfa046300d6e80045a20c9ec6a3d25370285a6dfac387ae688f7dea3e4fb9c52f10a202ec7beca7dce8d1d4044ac3e92617264d30e99a4903dfadeccb622c94e7ec32c60eae2bb1b1788dd78a1b6d43620edd3662a6c7b2cdab2ea77253b54fb88a840fe53e84340b66fb11b43ca181e5ec5a02244d2c06c3b354174c468f15b6dc5218ffe7d47bb35bdeb77d86679cf08f755b49bd598f8b53be5fe4abc849e3a0f1b9f2cbdb7377b275cc80a34ccd4ab4a4b75ad9fb6c2237b952e7d714930dac36fdb1f1a308228d5460c5e65726f291b7b90f21e0a7eca9bb2bbedce0c721e3f788bf31371d82ee87bb4c8cc462659561de115b44b3cc78a5e9052da76cb8867c9055b32aef0e765dfca3acb9857899be3a8a582d584a10354aa12beb925b35 := by decide +kernel
  have hden : bracketDen (focusAt (12 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x242493d04fa6439399603649e1e2c5778b3d203aa9ccda597aa925c66d89b47fc47b839a477ee1b6256a81fcb1d1e4564b60f5ca979422f7adba5d232de4a039440f4340f945caf6999defa34f592459150baa5a813f2d5ccd702cecb40eb165c90e511005d5bfc3bb37c63ab1c0755267d6375c4895483db81b1ef7a40a7b124b867587066e643dc155b99077b8ea3bfa046300d6e80045a20c9ec6a3d25370285a6dfac387ae688f7dea3e4fb9c52f10a202ec7beca7dce8d1d4044ac3e92617264d30e99a4903dfadeccb622c94e7ec32c60eae2bb1b1788dd78a1b6d43620edd3662a6c7b2cdab2ea77253b54fb88a840fe53e84340b66fb11b43ca181e5ec5a02244d2c06c3b354174c468f15b6dc5218ffe7d47bb35bdeb77d86679cf08f755b49bd598f8b53be5fe4abc849e3a0f1b9f2cbdb7377b275cc80a34ccd4ab4a4b75ad9fb6c2237b952e7d714930dac36fdb1f1a308228d5460c5e65726f291b7b90f21e0a7eca9bb2bbedce0c721e3f788bf31371d82ee87bb4c8cc462659561de115b44b3cc78a5e9052da76cb8867c9055b32aef0e765dfca3acb9857899be3a8a582d584a10354aa12beb925b35 : ℤ) + 5 = 0x242493d04fa6439399603649e1e2c5778b3d203aa9ccda597aa925c66d89b47fc47b839a477ee1b6256a81fcb1d1e4564b60f5ca979422f7adba5d232de4a039440f4340f945caf6999defa34f592459150baa5a813f2d5ccd702cecb40eb165c90e511005d5bfc3bb37c63ab1c0755267d6375c4895483db81b1ef7a40a7b124b867587066e643dc155b99077b8ea3bfa046300d6e80045a20c9ec6a3d25370285a6dfac387ae688f7dea3e4fb9c52f10a202ec7beca7dce8d1d4044ac3e92617264d30e99a4903dfadeccb622c94e7ec32c60eae2bb1b1788dd78a1b6d43620edd3662a6c7b2cdab2ea77253b54fb88a840fe53e84340b66fb11b43ca181e5ec5a02244d2c06c3b354174c468f15b6dc5218ffe7d47bb35bdeb77d86679cf08f755b49bd598f8b53be5fe4abc849e3a0f1b9f2cbdb7377b275cc80a34ccd4ab4a4b75ad9fb6c2237b952e7d714930dac36fdb1f1a308228d5460c5e65726f291b7b90f21e0a7eca9bb2bbedce0c721e3f788bf31371d82ee87bb4c8cc462659561de115b44b3cc78a5e9052da76cb8867c9055b32aef0e765dfca3acb9857899be3a8a582d584a10354aa12beb925b3a by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0013 :
    betaHardy (catalogLo (12 : Fin 1000)) * betaHardy (catalogHi (12 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
