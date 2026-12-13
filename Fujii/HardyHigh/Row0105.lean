import Fujii.HardyHigh.Row0105Part00
import Fujii.HardyHigh.Row0105Part01
import Fujii.HardyHigh.Row0105Part02
import Fujii.HardyHigh.Row0105Part03
import Fujii.HardyHigh.Row0105Part04
import Fujii.HardyHigh.Row0105Part05
import Fujii.HardyHigh.Row0105Part06
import Fujii.HardyHigh.Row0105Part07
import Fujii.HardyHigh.Row0105Part08
import Fujii.HardyHigh.Row0105Part09
import Fujii.HardyHigh.Row0105Part10
import Fujii.HardyHigh.Row0105Part11
import Fujii.HardyHigh.Row0105Part12
import Fujii.HardyHigh.Row0105Part13
import Fujii.HardyHigh.Row0105Part14
import Fujii.HardyHigh.Row0105Part15
import Fujii.HardyHigh.Row0105Part16
import Fujii.HardyHigh.Row0105Part17
import Fujii.HardyHigh.Row0105Part18
import Fujii.HardyHigh.Row0105Part19
import Fujii.HardyHigh.Row0105Part20
import Fujii.HardyHigh.Row0105Part21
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
  ⟨highNodesPart00, Row0105Part00.lo⟩,
  ⟨highNodesPart01, Row0105Part01.lo⟩,
  ⟨highNodesPart02, Row0105Part02.lo⟩,
  ⟨highNodesPart03, Row0105Part03.lo⟩,
  ⟨highNodesPart04, Row0105Part04.lo⟩,
  ⟨highNodesPart05, Row0105Part05.lo⟩,
  ⟨highNodesPart06, Row0105Part06.lo⟩,
  ⟨highNodesPart07, Row0105Part07.lo⟩,
  ⟨highNodesPart08, Row0105Part08.lo⟩,
  ⟨highNodesPart09, Row0105Part09.lo⟩,
  ⟨highNodesPart10, Row0105Part10.lo⟩,
  ⟨highNodesPart11, Row0105Part11.lo⟩,
  ⟨highNodesPart12, Row0105Part12.lo⟩,
  ⟨highNodesPart13, Row0105Part13.lo⟩,
  ⟨highNodesPart14, Row0105Part14.lo⟩,
  ⟨highNodesPart15, Row0105Part15.lo⟩,
  ⟨highNodesPart16, Row0105Part16.lo⟩,
  ⟨highNodesPart17, Row0105Part17.lo⟩,
  ⟨highNodesPart18, Row0105Part18.lo⟩,
  ⟨highNodesPart19, Row0105Part19.lo⟩,
  ⟨highNodesPart20, Row0105Part20.lo⟩,
  ⟨highNodesPart21, Row0105Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb098e8cb0d5e6cfa7bbb34dbd463111b1c7b585258d8282608136fbc71450c5f4cd642fcd7c109287d669a837338bf659c1da1dbe7595f79d3507bfd61f75bf0d2131dc558156452f7adbad0ee5a0edef333d945484f0539660ff5b1c51b5fd637a139ace187c0907e6cbbbed7c6e6e9e5c7a752ea707922552ba33f423b6eec7eeab1ae98955670e6087a091fd546f142353b512a148bb222ab3f95b35ba3f170c08ebd73a443d32d0e5ce582ac2008bbf59e47eae1f763e3ce40b69821a535d367e10731261f67feb0582cb5ef553c4e6c761334fb98b96e69e2713e823ff2483830a08d2ca08224428bef11bc01ee4ef983fadee9cafc81643b2d5666b4127daac63f452d6004cc03866adeccd8b41818235ef815bdab466624e7460bb7a7544b0e10909b555e4acd108d91caffa40b13a931adca9de35dfeb5537900be760e48f9729e144fc25258d678f50f49827209c0b2d98f39572bad1ef1d3f5cef24ce20152572fa286f8181b411f4e168810defd92df07e9f5100e9d99bdb0945fe5b049395a49b621db3793ecc679b788610b87d18b84b456fba0e01dd0ed22448d166d5efaacb965e209a502b5faf6ade5 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0105Part00.lo_sum,
    Row0105Part01.lo_sum,
    Row0105Part02.lo_sum,
    Row0105Part03.lo_sum,
    Row0105Part04.lo_sum,
    Row0105Part05.lo_sum,
    Row0105Part06.lo_sum,
    Row0105Part07.lo_sum,
    Row0105Part08.lo_sum,
    Row0105Part09.lo_sum,
    Row0105Part10.lo_sum,
    Row0105Part11.lo_sum,
    Row0105Part12.lo_sum,
    Row0105Part13.lo_sum,
    Row0105Part14.lo_sum,
    Row0105Part15.lo_sum,
    Row0105Part16.lo_sum,
    Row0105Part17.lo_sum,
    Row0105Part18.lo_sum,
    Row0105Part19.lo_sum,
    Row0105Part20.lo_sum,
    Row0105Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0105Part00.hi⟩,
  ⟨highNodesPart01, Row0105Part01.hi⟩,
  ⟨highNodesPart02, Row0105Part02.hi⟩,
  ⟨highNodesPart03, Row0105Part03.hi⟩,
  ⟨highNodesPart04, Row0105Part04.hi⟩,
  ⟨highNodesPart05, Row0105Part05.hi⟩,
  ⟨highNodesPart06, Row0105Part06.hi⟩,
  ⟨highNodesPart07, Row0105Part07.hi⟩,
  ⟨highNodesPart08, Row0105Part08.hi⟩,
  ⟨highNodesPart09, Row0105Part09.hi⟩,
  ⟨highNodesPart10, Row0105Part10.hi⟩,
  ⟨highNodesPart11, Row0105Part11.hi⟩,
  ⟨highNodesPart12, Row0105Part12.hi⟩,
  ⟨highNodesPart13, Row0105Part13.hi⟩,
  ⟨highNodesPart14, Row0105Part14.hi⟩,
  ⟨highNodesPart15, Row0105Part15.hi⟩,
  ⟨highNodesPart16, Row0105Part16.hi⟩,
  ⟨highNodesPart17, Row0105Part17.hi⟩,
  ⟨highNodesPart18, Row0105Part18.hi⟩,
  ⟨highNodesPart19, Row0105Part19.hi⟩,
  ⟨highNodesPart20, Row0105Part20.hi⟩,
  ⟨highNodesPart21, Row0105Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb098e8cb0d5e6cfa7bbb34dbd463111b1c7b585258d8282608136fbc71450c5f4cd642fcd7c109287d669a837338bf659c1da1dbe7595f79d3507bfd61f75bf0d2131dc558156452f7adbad0ee5a0edef333d945484f0539660ff5b1c51b5fd637a139ace187c0907e6cbbbed7c6e6e9e5c7a752ea707922552ba33f423b6eec7eeab1ae98955670e6087a091fd546f142353b512a148bb222ab3f95b35ba3f170c08ebd73a443d32d0e5ce582ac2008bbf59e47eae1f763e3ce40b69821a535d367e10731261f67feb0582cb5ef553c4e6c761334fb98b96e69e2713e823ff2483830a08d2ca08224428bef11bc01ee4ef983fadee9cafc81643b2d5666b4127daac63f452d6004cc03866adeccd8b41818235ef815bdab466624e7460bb7a7544b0e10909b555e4acd108d91caffa40b13a931adca9de35dfeb5537900be760e48f9729e144fc25258d678f50f49827209c0b2d98f39572bad1ef1d3f5cef24ce20152572fa286f8181b411f4e168810defd92df07e9f5100e9d99bdb0945fe5b049395a49b621db3793ecc679b788610b87d18b84b456fba0e01dd0ed22448d166d5efaacb965e209a502b5faf6adea (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0105Part00.hi_sum,
    Row0105Part01.hi_sum,
    Row0105Part02.hi_sum,
    Row0105Part03.hi_sum,
    Row0105Part04.hi_sum,
    Row0105Part05.hi_sum,
    Row0105Part06.hi_sum,
    Row0105Part07.hi_sum,
    Row0105Part08.hi_sum,
    Row0105Part09.hi_sum,
    Row0105Part10.hi_sum,
    Row0105Part11.hi_sum,
    Row0105Part12.hi_sum,
    Row0105Part13.hi_sum,
    Row0105Part14.hi_sum,
    Row0105Part15.hi_sum,
    Row0105Part16.hi_sum,
    Row0105Part17.hi_sum,
    Row0105Part18.hi_sum,
    Row0105Part19.hi_sum,
    Row0105Part20.hi_sum,
    Row0105Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (104 : Fin 1000) = true := by
  have hlo : (rowAt (104 : Fin 1000).val).lo = 0xb098e8cb0d5e6cfa7bbb34dbd463111b1c7b585258d8282608136fbc71450c5f4cd642fcd7c109287d669a837338bf659c1da1dbe7595f79d3507bfd61f75bf0d2131dc558156452f7adbad0ee5a0edef333d945484f0539660ff5b1c51b5fd637a139ace187c0907e6cbbbed7c6e6e9e5c7a752ea707922552ba33f423b6eec7eeab1ae98955670e6087a091fd546f142353b512a148bb222ab3f95b35ba3f170c08ebd73a443d32d0e5ce582ac2008bbf59e47eae1f763e3ce40b69821a535d367e10731261f67feb0582cb5ef553c4e6c761334fb98b96e69e2713e823ff2483830a08d2ca08224428bef11bc01ee4ef983fadee9cafc81643b2d5666b4127daac63f452d6004cc03866adeccd8b41818235ef815bdab466624e7460bb7a7544b0e10909b555e4acd108d91caffa40b13a931adca9de35dfeb5537900be760e48f9729e144fc25258d678f50f49827209c0b2d98f39572bad1ef1d3f5cef24ce20152572fa286f8181b411f4e168810defd92df07e9f5100e9d99bdb0945fe5b049395a49b621db3793ecc679b788610b87d18b84b456fba0e01dd0ed22448d166d5efaacb965e209a502b5faf6ade5 := by decide +kernel
  have hden : bracketDen (focusAt (104 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb098e8cb0d5e6cfa7bbb34dbd463111b1c7b585258d8282608136fbc71450c5f4cd642fcd7c109287d669a837338bf659c1da1dbe7595f79d3507bfd61f75bf0d2131dc558156452f7adbad0ee5a0edef333d945484f0539660ff5b1c51b5fd637a139ace187c0907e6cbbbed7c6e6e9e5c7a752ea707922552ba33f423b6eec7eeab1ae98955670e6087a091fd546f142353b512a148bb222ab3f95b35ba3f170c08ebd73a443d32d0e5ce582ac2008bbf59e47eae1f763e3ce40b69821a535d367e10731261f67feb0582cb5ef553c4e6c761334fb98b96e69e2713e823ff2483830a08d2ca08224428bef11bc01ee4ef983fadee9cafc81643b2d5666b4127daac63f452d6004cc03866adeccd8b41818235ef815bdab466624e7460bb7a7544b0e10909b555e4acd108d91caffa40b13a931adca9de35dfeb5537900be760e48f9729e144fc25258d678f50f49827209c0b2d98f39572bad1ef1d3f5cef24ce20152572fa286f8181b411f4e168810defd92df07e9f5100e9d99bdb0945fe5b049395a49b621db3793ecc679b788610b87d18b84b456fba0e01dd0ed22448d166d5efaacb965e209a502b5faf6ade5 : ℤ) + 5 = 0xb098e8cb0d5e6cfa7bbb34dbd463111b1c7b585258d8282608136fbc71450c5f4cd642fcd7c109287d669a837338bf659c1da1dbe7595f79d3507bfd61f75bf0d2131dc558156452f7adbad0ee5a0edef333d945484f0539660ff5b1c51b5fd637a139ace187c0907e6cbbbed7c6e6e9e5c7a752ea707922552ba33f423b6eec7eeab1ae98955670e6087a091fd546f142353b512a148bb222ab3f95b35ba3f170c08ebd73a443d32d0e5ce582ac2008bbf59e47eae1f763e3ce40b69821a535d367e10731261f67feb0582cb5ef553c4e6c761334fb98b96e69e2713e823ff2483830a08d2ca08224428bef11bc01ee4ef983fadee9cafc81643b2d5666b4127daac63f452d6004cc03866adeccd8b41818235ef815bdab466624e7460bb7a7544b0e10909b555e4acd108d91caffa40b13a931adca9de35dfeb5537900be760e48f9729e144fc25258d678f50f49827209c0b2d98f39572bad1ef1d3f5cef24ce20152572fa286f8181b411f4e168810defd92df07e9f5100e9d99bdb0945fe5b049395a49b621db3793ecc679b788610b87d18b84b456fba0e01dd0ed22448d166d5efaacb965e209a502b5faf6adea by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0105 :
    betaHardy (catalogLo (104 : Fin 1000)) * betaHardy (catalogHi (104 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
