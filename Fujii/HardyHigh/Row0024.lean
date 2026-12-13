import Fujii.HardyHigh.Row0024Part00
import Fujii.HardyHigh.Row0024Part01
import Fujii.HardyHigh.Row0024Part02
import Fujii.HardyHigh.Row0024Part03
import Fujii.HardyHigh.Row0024Part04
import Fujii.HardyHigh.Row0024Part05
import Fujii.HardyHigh.Row0024Part06
import Fujii.HardyHigh.Row0024Part07
import Fujii.HardyHigh.Row0024Part08
import Fujii.HardyHigh.Row0024Part09
import Fujii.HardyHigh.Row0024Part10
import Fujii.HardyHigh.Row0024Part11
import Fujii.HardyHigh.Row0024Part12
import Fujii.HardyHigh.Row0024Part13
import Fujii.HardyHigh.Row0024Part14
import Fujii.HardyHigh.Row0024Part15
import Fujii.HardyHigh.Row0024Part16
import Fujii.HardyHigh.Row0024Part17
import Fujii.HardyHigh.Row0024Part18
import Fujii.HardyHigh.Row0024Part19
import Fujii.HardyHigh.Row0024Part20
import Fujii.HardyHigh.Row0024Part21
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
  ⟨highNodesPart00, Row0024Part00.lo⟩,
  ⟨highNodesPart01, Row0024Part01.lo⟩,
  ⟨highNodesPart02, Row0024Part02.lo⟩,
  ⟨highNodesPart03, Row0024Part03.lo⟩,
  ⟨highNodesPart04, Row0024Part04.lo⟩,
  ⟨highNodesPart05, Row0024Part05.lo⟩,
  ⟨highNodesPart06, Row0024Part06.lo⟩,
  ⟨highNodesPart07, Row0024Part07.lo⟩,
  ⟨highNodesPart08, Row0024Part08.lo⟩,
  ⟨highNodesPart09, Row0024Part09.lo⟩,
  ⟨highNodesPart10, Row0024Part10.lo⟩,
  ⟨highNodesPart11, Row0024Part11.lo⟩,
  ⟨highNodesPart12, Row0024Part12.lo⟩,
  ⟨highNodesPart13, Row0024Part13.lo⟩,
  ⟨highNodesPart14, Row0024Part14.lo⟩,
  ⟨highNodesPart15, Row0024Part15.lo⟩,
  ⟨highNodesPart16, Row0024Part16.lo⟩,
  ⟨highNodesPart17, Row0024Part17.lo⟩,
  ⟨highNodesPart18, Row0024Part18.lo⟩,
  ⟨highNodesPart19, Row0024Part19.lo⟩,
  ⟨highNodesPart20, Row0024Part20.lo⟩,
  ⟨highNodesPart21, Row0024Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x38ef3323595323b84d69c0982de0146aeee6052f045deedff4884eace851973c7150d20758eee1bbb4e479dc3c009e3a5a02a53851c578ce194fe54e7a6db2cd24727bf7d1cdeb66c2ac4d0a70a1449b76aaa885acfefda6166acd02a11353161a5183835f7f4e051da9e24aa48882572cf3b291c6580eaa300a7f5bcd2a2ca3c3da1774ffb5e9ef1fe3053d0fd56354523502cba2afa42a3074d5d87ed1f336e13179cd027cd83f8e53b72fe8bec5ffa9bc84676c1a0511048f47bb8228f88ab0bb0f75d3b314ab300893902f21737456c6b77a9bfc2cacd5980012080007ce9867e7ff4746ec1598da85dfa26df76fc173d9ae39c0a15fc9671216e5d90d07e57ba0dbeb12995e820532652dc355fe97c1e5070deb844d93653692e72890ff46f22533420abe2bb01412ad322781d37ba69ac7b77a28ed49747f222d35ff02f7b8b02302783b74e8a7e02761dd9071abbf1e0fa99274ca6d5ca8a6dfb957a0ec4db9413f3a363e1bbfa92762ce5fb0f4f321d68d6aa94ed4ab97e409936579a9a4475f1d69e15e896b306f81f21d524b046b6077dd5b4b25f00db0b7c3cbadf8d7040295b17f5ed5cd44b9b426d0afba (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0024Part00.lo_sum,
    Row0024Part01.lo_sum,
    Row0024Part02.lo_sum,
    Row0024Part03.lo_sum,
    Row0024Part04.lo_sum,
    Row0024Part05.lo_sum,
    Row0024Part06.lo_sum,
    Row0024Part07.lo_sum,
    Row0024Part08.lo_sum,
    Row0024Part09.lo_sum,
    Row0024Part10.lo_sum,
    Row0024Part11.lo_sum,
    Row0024Part12.lo_sum,
    Row0024Part13.lo_sum,
    Row0024Part14.lo_sum,
    Row0024Part15.lo_sum,
    Row0024Part16.lo_sum,
    Row0024Part17.lo_sum,
    Row0024Part18.lo_sum,
    Row0024Part19.lo_sum,
    Row0024Part20.lo_sum,
    Row0024Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0024Part00.hi⟩,
  ⟨highNodesPart01, Row0024Part01.hi⟩,
  ⟨highNodesPart02, Row0024Part02.hi⟩,
  ⟨highNodesPart03, Row0024Part03.hi⟩,
  ⟨highNodesPart04, Row0024Part04.hi⟩,
  ⟨highNodesPart05, Row0024Part05.hi⟩,
  ⟨highNodesPart06, Row0024Part06.hi⟩,
  ⟨highNodesPart07, Row0024Part07.hi⟩,
  ⟨highNodesPart08, Row0024Part08.hi⟩,
  ⟨highNodesPart09, Row0024Part09.hi⟩,
  ⟨highNodesPart10, Row0024Part10.hi⟩,
  ⟨highNodesPart11, Row0024Part11.hi⟩,
  ⟨highNodesPart12, Row0024Part12.hi⟩,
  ⟨highNodesPart13, Row0024Part13.hi⟩,
  ⟨highNodesPart14, Row0024Part14.hi⟩,
  ⟨highNodesPart15, Row0024Part15.hi⟩,
  ⟨highNodesPart16, Row0024Part16.hi⟩,
  ⟨highNodesPart17, Row0024Part17.hi⟩,
  ⟨highNodesPart18, Row0024Part18.hi⟩,
  ⟨highNodesPart19, Row0024Part19.hi⟩,
  ⟨highNodesPart20, Row0024Part20.hi⟩,
  ⟨highNodesPart21, Row0024Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x38ef3323595323b84d69c0982de0146aeee6052f045deedff4884eace851973c7150d20758eee1bbb4e479dc3c009e3a5a02a53851c578ce194fe54e7a6db2cd24727bf7d1cdeb66c2ac4d0a70a1449b76aaa885acfefda6166acd02a11353161a5183835f7f4e051da9e24aa48882572cf3b291c6580eaa300a7f5bcd2a2ca3c3da1774ffb5e9ef1fe3053d0fd56354523502cba2afa42a3074d5d87ed1f336e13179cd027cd83f8e53b72fe8bec5ffa9bc84676c1a0511048f47bb8228f88ab0bb0f75d3b314ab300893902f21737456c6b77a9bfc2cacd5980012080007ce9867e7ff4746ec1598da85dfa26df76fc173d9ae39c0a15fc9671216e5d90d07e57ba0dbeb12995e820532652dc355fe97c1e5070deb844d93653692e72890ff46f22533420abe2bb01412ad322781d37ba69ac7b77a28ed49747f222d35ff02f7b8b02302783b74e8a7e02761dd9071abbf1e0fa99274ca6d5ca8a6dfb957a0ec4db9413f3a363e1bbfa92762ce5fb0f4f321d68d6aa94ed4ab97e409936579a9a4475f1d69e15e896b306f81f21d524b046b6077dd5b4b25f00db0b7c3cbadf8d7040295b17f5ed5cd44b9b426d0afbf (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0024Part00.hi_sum,
    Row0024Part01.hi_sum,
    Row0024Part02.hi_sum,
    Row0024Part03.hi_sum,
    Row0024Part04.hi_sum,
    Row0024Part05.hi_sum,
    Row0024Part06.hi_sum,
    Row0024Part07.hi_sum,
    Row0024Part08.hi_sum,
    Row0024Part09.hi_sum,
    Row0024Part10.hi_sum,
    Row0024Part11.hi_sum,
    Row0024Part12.hi_sum,
    Row0024Part13.hi_sum,
    Row0024Part14.hi_sum,
    Row0024Part15.hi_sum,
    Row0024Part16.hi_sum,
    Row0024Part17.hi_sum,
    Row0024Part18.hi_sum,
    Row0024Part19.hi_sum,
    Row0024Part20.hi_sum,
    Row0024Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (23 : Fin 1000) = true := by
  have hlo : (rowAt (23 : Fin 1000).val).lo = 0x38ef3323595323b84d69c0982de0146aeee6052f045deedff4884eace851973c7150d20758eee1bbb4e479dc3c009e3a5a02a53851c578ce194fe54e7a6db2cd24727bf7d1cdeb66c2ac4d0a70a1449b76aaa885acfefda6166acd02a11353161a5183835f7f4e051da9e24aa48882572cf3b291c6580eaa300a7f5bcd2a2ca3c3da1774ffb5e9ef1fe3053d0fd56354523502cba2afa42a3074d5d87ed1f336e13179cd027cd83f8e53b72fe8bec5ffa9bc84676c1a0511048f47bb8228f88ab0bb0f75d3b314ab300893902f21737456c6b77a9bfc2cacd5980012080007ce9867e7ff4746ec1598da85dfa26df76fc173d9ae39c0a15fc9671216e5d90d07e57ba0dbeb12995e820532652dc355fe97c1e5070deb844d93653692e72890ff46f22533420abe2bb01412ad322781d37ba69ac7b77a28ed49747f222d35ff02f7b8b02302783b74e8a7e02761dd9071abbf1e0fa99274ca6d5ca8a6dfb957a0ec4db9413f3a363e1bbfa92762ce5fb0f4f321d68d6aa94ed4ab97e409936579a9a4475f1d69e15e896b306f81f21d524b046b6077dd5b4b25f00db0b7c3cbadf8d7040295b17f5ed5cd44b9b426d0afba := by decide +kernel
  have hden : bracketDen (focusAt (23 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x38ef3323595323b84d69c0982de0146aeee6052f045deedff4884eace851973c7150d20758eee1bbb4e479dc3c009e3a5a02a53851c578ce194fe54e7a6db2cd24727bf7d1cdeb66c2ac4d0a70a1449b76aaa885acfefda6166acd02a11353161a5183835f7f4e051da9e24aa48882572cf3b291c6580eaa300a7f5bcd2a2ca3c3da1774ffb5e9ef1fe3053d0fd56354523502cba2afa42a3074d5d87ed1f336e13179cd027cd83f8e53b72fe8bec5ffa9bc84676c1a0511048f47bb8228f88ab0bb0f75d3b314ab300893902f21737456c6b77a9bfc2cacd5980012080007ce9867e7ff4746ec1598da85dfa26df76fc173d9ae39c0a15fc9671216e5d90d07e57ba0dbeb12995e820532652dc355fe97c1e5070deb844d93653692e72890ff46f22533420abe2bb01412ad322781d37ba69ac7b77a28ed49747f222d35ff02f7b8b02302783b74e8a7e02761dd9071abbf1e0fa99274ca6d5ca8a6dfb957a0ec4db9413f3a363e1bbfa92762ce5fb0f4f321d68d6aa94ed4ab97e409936579a9a4475f1d69e15e896b306f81f21d524b046b6077dd5b4b25f00db0b7c3cbadf8d7040295b17f5ed5cd44b9b426d0afba : ℤ) + 5 = 0x38ef3323595323b84d69c0982de0146aeee6052f045deedff4884eace851973c7150d20758eee1bbb4e479dc3c009e3a5a02a53851c578ce194fe54e7a6db2cd24727bf7d1cdeb66c2ac4d0a70a1449b76aaa885acfefda6166acd02a11353161a5183835f7f4e051da9e24aa48882572cf3b291c6580eaa300a7f5bcd2a2ca3c3da1774ffb5e9ef1fe3053d0fd56354523502cba2afa42a3074d5d87ed1f336e13179cd027cd83f8e53b72fe8bec5ffa9bc84676c1a0511048f47bb8228f88ab0bb0f75d3b314ab300893902f21737456c6b77a9bfc2cacd5980012080007ce9867e7ff4746ec1598da85dfa26df76fc173d9ae39c0a15fc9671216e5d90d07e57ba0dbeb12995e820532652dc355fe97c1e5070deb844d93653692e72890ff46f22533420abe2bb01412ad322781d37ba69ac7b77a28ed49747f222d35ff02f7b8b02302783b74e8a7e02761dd9071abbf1e0fa99274ca6d5ca8a6dfb957a0ec4db9413f3a363e1bbfa92762ce5fb0f4f321d68d6aa94ed4ab97e409936579a9a4475f1d69e15e896b306f81f21d524b046b6077dd5b4b25f00db0b7c3cbadf8d7040295b17f5ed5cd44b9b426d0afbf by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0024 :
    betaHardy (catalogLo (23 : Fin 1000)) * betaHardy (catalogHi (23 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
