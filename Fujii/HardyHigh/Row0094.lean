import Fujii.HardyHigh.Row0094Part00
import Fujii.HardyHigh.Row0094Part01
import Fujii.HardyHigh.Row0094Part02
import Fujii.HardyHigh.Row0094Part03
import Fujii.HardyHigh.Row0094Part04
import Fujii.HardyHigh.Row0094Part05
import Fujii.HardyHigh.Row0094Part06
import Fujii.HardyHigh.Row0094Part07
import Fujii.HardyHigh.Row0094Part08
import Fujii.HardyHigh.Row0094Part09
import Fujii.HardyHigh.Row0094Part10
import Fujii.HardyHigh.Row0094Part11
import Fujii.HardyHigh.Row0094Part12
import Fujii.HardyHigh.Row0094Part13
import Fujii.HardyHigh.Row0094Part14
import Fujii.HardyHigh.Row0094Part15
import Fujii.HardyHigh.Row0094Part16
import Fujii.HardyHigh.Row0094Part17
import Fujii.HardyHigh.Row0094Part18
import Fujii.HardyHigh.Row0094Part19
import Fujii.HardyHigh.Row0094Part20
import Fujii.HardyHigh.Row0094Part21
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
  ⟨highNodesPart00, Row0094Part00.lo⟩,
  ⟨highNodesPart01, Row0094Part01.lo⟩,
  ⟨highNodesPart02, Row0094Part02.lo⟩,
  ⟨highNodesPart03, Row0094Part03.lo⟩,
  ⟨highNodesPart04, Row0094Part04.lo⟩,
  ⟨highNodesPart05, Row0094Part05.lo⟩,
  ⟨highNodesPart06, Row0094Part06.lo⟩,
  ⟨highNodesPart07, Row0094Part07.lo⟩,
  ⟨highNodesPart08, Row0094Part08.lo⟩,
  ⟨highNodesPart09, Row0094Part09.lo⟩,
  ⟨highNodesPart10, Row0094Part10.lo⟩,
  ⟨highNodesPart11, Row0094Part11.lo⟩,
  ⟨highNodesPart12, Row0094Part12.lo⟩,
  ⟨highNodesPart13, Row0094Part13.lo⟩,
  ⟨highNodesPart14, Row0094Part14.lo⟩,
  ⟨highNodesPart15, Row0094Part15.lo⟩,
  ⟨highNodesPart16, Row0094Part16.lo⟩,
  ⟨highNodesPart17, Row0094Part17.lo⟩,
  ⟨highNodesPart18, Row0094Part18.lo⟩,
  ⟨highNodesPart19, Row0094Part19.lo⟩,
  ⟨highNodesPart20, Row0094Part20.lo⟩,
  ⟨highNodesPart21, Row0094Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa1683ac8c3422336b7a5555406a5550ab4c9f500ca8f44806d572c1563ac0b9047cde3a5196c536853aff22884a65b243af01864d6be9a6855e019e8f96c6ef5083dd5c15f5feac246ee28b3e64f52140cebee0718dba9803c4c76bb7aaf5a225b11cd4c81057daea3bf965a172b7eccf03a90bfe5192be91309c9ecbf08f23ce5ec853cbbeaaf55679e0ff868c01043a8d259a3d9a5288c8ef37b3dfbf97df01b2cf79ffc639e8ba7fc7ca5110caf14637ce6d521f6c1bf9ed913a1f5cb0099240fda55943db181fa08a1a718ba302c0ddc5072180ea2a416d20ebbb67b4eb39a9e70cfe994e543b461faafcd1a1009bdab6ced2c776a78086a74f6014d30a56846497293376576a13e72ee8330bcbe7a5d1f30d90d375a703d03e60f8fc42b035a865314fe7cdd425608530e5f9c32e6fb2898be745ca7855979a0cabf13884d764c56e8a1b671536c019d854d637752004249aa7d7b06ade7901edc322e8c51ef99535efe5d045f5fe5ed93eb4cefe64cd8093cec97bb56d296dbe612bb1544b2f2e423f01b61f01a402c647e161665d62adcaf42d2b3b0765203f04212443e29d08526887cee45b22def5ed8e6575e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0094Part00.lo_sum,
    Row0094Part01.lo_sum,
    Row0094Part02.lo_sum,
    Row0094Part03.lo_sum,
    Row0094Part04.lo_sum,
    Row0094Part05.lo_sum,
    Row0094Part06.lo_sum,
    Row0094Part07.lo_sum,
    Row0094Part08.lo_sum,
    Row0094Part09.lo_sum,
    Row0094Part10.lo_sum,
    Row0094Part11.lo_sum,
    Row0094Part12.lo_sum,
    Row0094Part13.lo_sum,
    Row0094Part14.lo_sum,
    Row0094Part15.lo_sum,
    Row0094Part16.lo_sum,
    Row0094Part17.lo_sum,
    Row0094Part18.lo_sum,
    Row0094Part19.lo_sum,
    Row0094Part20.lo_sum,
    Row0094Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0094Part00.hi⟩,
  ⟨highNodesPart01, Row0094Part01.hi⟩,
  ⟨highNodesPart02, Row0094Part02.hi⟩,
  ⟨highNodesPart03, Row0094Part03.hi⟩,
  ⟨highNodesPart04, Row0094Part04.hi⟩,
  ⟨highNodesPart05, Row0094Part05.hi⟩,
  ⟨highNodesPart06, Row0094Part06.hi⟩,
  ⟨highNodesPart07, Row0094Part07.hi⟩,
  ⟨highNodesPart08, Row0094Part08.hi⟩,
  ⟨highNodesPart09, Row0094Part09.hi⟩,
  ⟨highNodesPart10, Row0094Part10.hi⟩,
  ⟨highNodesPart11, Row0094Part11.hi⟩,
  ⟨highNodesPart12, Row0094Part12.hi⟩,
  ⟨highNodesPart13, Row0094Part13.hi⟩,
  ⟨highNodesPart14, Row0094Part14.hi⟩,
  ⟨highNodesPart15, Row0094Part15.hi⟩,
  ⟨highNodesPart16, Row0094Part16.hi⟩,
  ⟨highNodesPart17, Row0094Part17.hi⟩,
  ⟨highNodesPart18, Row0094Part18.hi⟩,
  ⟨highNodesPart19, Row0094Part19.hi⟩,
  ⟨highNodesPart20, Row0094Part20.hi⟩,
  ⟨highNodesPart21, Row0094Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa1683ac8c3422336b7a5555406a5550ab4c9f500ca8f44806d572c1563ac0b9047cde3a5196c536853aff22884a65b243af01864d6be9a6855e019e8f96c6ef5083dd5c15f5feac246ee28b3e64f52140cebee0718dba9803c4c76bb7aaf5a225b11cd4c81057daea3bf965a172b7eccf03a90bfe5192be91309c9ecbf08f23ce5ec853cbbeaaf55679e0ff868c01043a8d259a3d9a5288c8ef37b3dfbf97df01b2cf79ffc639e8ba7fc7ca5110caf14637ce6d521f6c1bf9ed913a1f5cb0099240fda55943db181fa08a1a718ba302c0ddc5072180ea2a416d20ebbb67b4eb39a9e70cfe994e543b461faafcd1a1009bdab6ced2c776a78086a74f6014d30a56846497293376576a13e72ee8330bcbe7a5d1f30d90d375a703d03e60f8fc42b035a865314fe7cdd425608530e5f9c32e6fb2898be745ca7855979a0cabf13884d764c56e8a1b671536c019d854d637752004249aa7d7b06ade7901edc322e8c51ef99535efe5d045f5fe5ed93eb4cefe64cd8093cec97bb56d296dbe612bb1544b2f2e423f01b61f01a402c647e161665d62adcaf42d2b3b0765203f04212443e29d08526887cee45b22def5ed8e65763 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0094Part00.hi_sum,
    Row0094Part01.hi_sum,
    Row0094Part02.hi_sum,
    Row0094Part03.hi_sum,
    Row0094Part04.hi_sum,
    Row0094Part05.hi_sum,
    Row0094Part06.hi_sum,
    Row0094Part07.hi_sum,
    Row0094Part08.hi_sum,
    Row0094Part09.hi_sum,
    Row0094Part10.hi_sum,
    Row0094Part11.hi_sum,
    Row0094Part12.hi_sum,
    Row0094Part13.hi_sum,
    Row0094Part14.hi_sum,
    Row0094Part15.hi_sum,
    Row0094Part16.hi_sum,
    Row0094Part17.hi_sum,
    Row0094Part18.hi_sum,
    Row0094Part19.hi_sum,
    Row0094Part20.hi_sum,
    Row0094Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (93 : Fin 1000) = true := by
  have hlo : (rowAt (93 : Fin 1000).val).lo = 0xa1683ac8c3422336b7a5555406a5550ab4c9f500ca8f44806d572c1563ac0b9047cde3a5196c536853aff22884a65b243af01864d6be9a6855e019e8f96c6ef5083dd5c15f5feac246ee28b3e64f52140cebee0718dba9803c4c76bb7aaf5a225b11cd4c81057daea3bf965a172b7eccf03a90bfe5192be91309c9ecbf08f23ce5ec853cbbeaaf55679e0ff868c01043a8d259a3d9a5288c8ef37b3dfbf97df01b2cf79ffc639e8ba7fc7ca5110caf14637ce6d521f6c1bf9ed913a1f5cb0099240fda55943db181fa08a1a718ba302c0ddc5072180ea2a416d20ebbb67b4eb39a9e70cfe994e543b461faafcd1a1009bdab6ced2c776a78086a74f6014d30a56846497293376576a13e72ee8330bcbe7a5d1f30d90d375a703d03e60f8fc42b035a865314fe7cdd425608530e5f9c32e6fb2898be745ca7855979a0cabf13884d764c56e8a1b671536c019d854d637752004249aa7d7b06ade7901edc322e8c51ef99535efe5d045f5fe5ed93eb4cefe64cd8093cec97bb56d296dbe612bb1544b2f2e423f01b61f01a402c647e161665d62adcaf42d2b3b0765203f04212443e29d08526887cee45b22def5ed8e6575e := by decide +kernel
  have hden : bracketDen (focusAt (93 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa1683ac8c3422336b7a5555406a5550ab4c9f500ca8f44806d572c1563ac0b9047cde3a5196c536853aff22884a65b243af01864d6be9a6855e019e8f96c6ef5083dd5c15f5feac246ee28b3e64f52140cebee0718dba9803c4c76bb7aaf5a225b11cd4c81057daea3bf965a172b7eccf03a90bfe5192be91309c9ecbf08f23ce5ec853cbbeaaf55679e0ff868c01043a8d259a3d9a5288c8ef37b3dfbf97df01b2cf79ffc639e8ba7fc7ca5110caf14637ce6d521f6c1bf9ed913a1f5cb0099240fda55943db181fa08a1a718ba302c0ddc5072180ea2a416d20ebbb67b4eb39a9e70cfe994e543b461faafcd1a1009bdab6ced2c776a78086a74f6014d30a56846497293376576a13e72ee8330bcbe7a5d1f30d90d375a703d03e60f8fc42b035a865314fe7cdd425608530e5f9c32e6fb2898be745ca7855979a0cabf13884d764c56e8a1b671536c019d854d637752004249aa7d7b06ade7901edc322e8c51ef99535efe5d045f5fe5ed93eb4cefe64cd8093cec97bb56d296dbe612bb1544b2f2e423f01b61f01a402c647e161665d62adcaf42d2b3b0765203f04212443e29d08526887cee45b22def5ed8e6575e : ℤ) + 5 = 0xa1683ac8c3422336b7a5555406a5550ab4c9f500ca8f44806d572c1563ac0b9047cde3a5196c536853aff22884a65b243af01864d6be9a6855e019e8f96c6ef5083dd5c15f5feac246ee28b3e64f52140cebee0718dba9803c4c76bb7aaf5a225b11cd4c81057daea3bf965a172b7eccf03a90bfe5192be91309c9ecbf08f23ce5ec853cbbeaaf55679e0ff868c01043a8d259a3d9a5288c8ef37b3dfbf97df01b2cf79ffc639e8ba7fc7ca5110caf14637ce6d521f6c1bf9ed913a1f5cb0099240fda55943db181fa08a1a718ba302c0ddc5072180ea2a416d20ebbb67b4eb39a9e70cfe994e543b461faafcd1a1009bdab6ced2c776a78086a74f6014d30a56846497293376576a13e72ee8330bcbe7a5d1f30d90d375a703d03e60f8fc42b035a865314fe7cdd425608530e5f9c32e6fb2898be745ca7855979a0cabf13884d764c56e8a1b671536c019d854d637752004249aa7d7b06ade7901edc322e8c51ef99535efe5d045f5fe5ed93eb4cefe64cd8093cec97bb56d296dbe612bb1544b2f2e423f01b61f01a402c647e161665d62adcaf42d2b3b0765203f04212443e29d08526887cee45b22def5ed8e65763 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0094 :
    betaHardy (catalogLo (93 : Fin 1000)) * betaHardy (catalogHi (93 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
