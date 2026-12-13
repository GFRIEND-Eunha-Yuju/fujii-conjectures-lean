import Fujii.HardyHigh.Row0096Part00
import Fujii.HardyHigh.Row0096Part01
import Fujii.HardyHigh.Row0096Part02
import Fujii.HardyHigh.Row0096Part03
import Fujii.HardyHigh.Row0096Part04
import Fujii.HardyHigh.Row0096Part05
import Fujii.HardyHigh.Row0096Part06
import Fujii.HardyHigh.Row0096Part07
import Fujii.HardyHigh.Row0096Part08
import Fujii.HardyHigh.Row0096Part09
import Fujii.HardyHigh.Row0096Part10
import Fujii.HardyHigh.Row0096Part11
import Fujii.HardyHigh.Row0096Part12
import Fujii.HardyHigh.Row0096Part13
import Fujii.HardyHigh.Row0096Part14
import Fujii.HardyHigh.Row0096Part15
import Fujii.HardyHigh.Row0096Part16
import Fujii.HardyHigh.Row0096Part17
import Fujii.HardyHigh.Row0096Part18
import Fujii.HardyHigh.Row0096Part19
import Fujii.HardyHigh.Row0096Part20
import Fujii.HardyHigh.Row0096Part21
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
  ⟨highNodesPart00, Row0096Part00.lo⟩,
  ⟨highNodesPart01, Row0096Part01.lo⟩,
  ⟨highNodesPart02, Row0096Part02.lo⟩,
  ⟨highNodesPart03, Row0096Part03.lo⟩,
  ⟨highNodesPart04, Row0096Part04.lo⟩,
  ⟨highNodesPart05, Row0096Part05.lo⟩,
  ⟨highNodesPart06, Row0096Part06.lo⟩,
  ⟨highNodesPart07, Row0096Part07.lo⟩,
  ⟨highNodesPart08, Row0096Part08.lo⟩,
  ⟨highNodesPart09, Row0096Part09.lo⟩,
  ⟨highNodesPart10, Row0096Part10.lo⟩,
  ⟨highNodesPart11, Row0096Part11.lo⟩,
  ⟨highNodesPart12, Row0096Part12.lo⟩,
  ⟨highNodesPart13, Row0096Part13.lo⟩,
  ⟨highNodesPart14, Row0096Part14.lo⟩,
  ⟨highNodesPart15, Row0096Part15.lo⟩,
  ⟨highNodesPart16, Row0096Part16.lo⟩,
  ⟨highNodesPart17, Row0096Part17.lo⟩,
  ⟨highNodesPart18, Row0096Part18.lo⟩,
  ⟨highNodesPart19, Row0096Part19.lo⟩,
  ⟨highNodesPart20, Row0096Part20.lo⟩,
  ⟨highNodesPart21, Row0096Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa4bb2d9ab430adc8d14a6eb0a7bceae44fc043ed3b2b9cbfb274c3b4719725ecdb1c2a530ae1e620a68e3cd81c8bae9bfb90946635072fb7d8278bf048dd91d19078a1e6e6c10de4264f0a9185407d2c72821603d3da83b52faf09b048241fa387ea980c5b05793795ff162b18dc4883c8ca3d3fba210b2b9c036c953173c593ddd977c933099ce3ae837f5630e5ccc446bc367b79f126644d090b97dded9721d73781374ff94c42f19425a808954f319ff44691518083f7cbcec2382ba1a4a3bb095eddd1d18596c1572b105998f1bd4588edb98f55d3ac32803b4858ffea7990195f15dc718ff95a516a54ab82aaafc6b2f6517162bfe0059dceb5a6edd846787f02e0af3264b017e4cca5a90dc8d8df6aa13e6f527afe4c3cb4642e6fe3723bbee0e8fd6a0e98a5a9e9711f346f8096422f82a9ed08c2bb010167372f4cf8da23834d41243fb698aa266249254757cd885c48014922f8962536c1242b29cfa48176a6adb57eee5990437db7b0927f689b0ec147b77b0e5788a68d88f300b52faaed96c654577c5139d98c9dcceab00da0e7105cc30f48b867a4b6674abcc4f527961a19937656969a0f0af61f00594c (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0096Part00.lo_sum,
    Row0096Part01.lo_sum,
    Row0096Part02.lo_sum,
    Row0096Part03.lo_sum,
    Row0096Part04.lo_sum,
    Row0096Part05.lo_sum,
    Row0096Part06.lo_sum,
    Row0096Part07.lo_sum,
    Row0096Part08.lo_sum,
    Row0096Part09.lo_sum,
    Row0096Part10.lo_sum,
    Row0096Part11.lo_sum,
    Row0096Part12.lo_sum,
    Row0096Part13.lo_sum,
    Row0096Part14.lo_sum,
    Row0096Part15.lo_sum,
    Row0096Part16.lo_sum,
    Row0096Part17.lo_sum,
    Row0096Part18.lo_sum,
    Row0096Part19.lo_sum,
    Row0096Part20.lo_sum,
    Row0096Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0096Part00.hi⟩,
  ⟨highNodesPart01, Row0096Part01.hi⟩,
  ⟨highNodesPart02, Row0096Part02.hi⟩,
  ⟨highNodesPart03, Row0096Part03.hi⟩,
  ⟨highNodesPart04, Row0096Part04.hi⟩,
  ⟨highNodesPart05, Row0096Part05.hi⟩,
  ⟨highNodesPart06, Row0096Part06.hi⟩,
  ⟨highNodesPart07, Row0096Part07.hi⟩,
  ⟨highNodesPart08, Row0096Part08.hi⟩,
  ⟨highNodesPart09, Row0096Part09.hi⟩,
  ⟨highNodesPart10, Row0096Part10.hi⟩,
  ⟨highNodesPart11, Row0096Part11.hi⟩,
  ⟨highNodesPart12, Row0096Part12.hi⟩,
  ⟨highNodesPart13, Row0096Part13.hi⟩,
  ⟨highNodesPart14, Row0096Part14.hi⟩,
  ⟨highNodesPart15, Row0096Part15.hi⟩,
  ⟨highNodesPart16, Row0096Part16.hi⟩,
  ⟨highNodesPart17, Row0096Part17.hi⟩,
  ⟨highNodesPart18, Row0096Part18.hi⟩,
  ⟨highNodesPart19, Row0096Part19.hi⟩,
  ⟨highNodesPart20, Row0096Part20.hi⟩,
  ⟨highNodesPart21, Row0096Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa4bb2d9ab430adc8d14a6eb0a7bceae44fc043ed3b2b9cbfb274c3b4719725ecdb1c2a530ae1e620a68e3cd81c8bae9bfb90946635072fb7d8278bf048dd91d19078a1e6e6c10de4264f0a9185407d2c72821603d3da83b52faf09b048241fa387ea980c5b05793795ff162b18dc4883c8ca3d3fba210b2b9c036c953173c593ddd977c933099ce3ae837f5630e5ccc446bc367b79f126644d090b97dded9721d73781374ff94c42f19425a808954f319ff44691518083f7cbcec2382ba1a4a3bb095eddd1d18596c1572b105998f1bd4588edb98f55d3ac32803b4858ffea7990195f15dc718ff95a516a54ab82aaafc6b2f6517162bfe0059dceb5a6edd846787f02e0af3264b017e4cca5a90dc8d8df6aa13e6f527afe4c3cb4642e6fe3723bbee0e8fd6a0e98a5a9e9711f346f8096422f82a9ed08c2bb010167372f4cf8da23834d41243fb698aa266249254757cd885c48014922f8962536c1242b29cfa48176a6adb57eee5990437db7b0927f689b0ec147b77b0e5788a68d88f300b52faaed96c654577c5139d98c9dcceab00da0e7105cc30f48b867a4b6674abcc4f527961a19937656969a0f0af61f005951 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0096Part00.hi_sum,
    Row0096Part01.hi_sum,
    Row0096Part02.hi_sum,
    Row0096Part03.hi_sum,
    Row0096Part04.hi_sum,
    Row0096Part05.hi_sum,
    Row0096Part06.hi_sum,
    Row0096Part07.hi_sum,
    Row0096Part08.hi_sum,
    Row0096Part09.hi_sum,
    Row0096Part10.hi_sum,
    Row0096Part11.hi_sum,
    Row0096Part12.hi_sum,
    Row0096Part13.hi_sum,
    Row0096Part14.hi_sum,
    Row0096Part15.hi_sum,
    Row0096Part16.hi_sum,
    Row0096Part17.hi_sum,
    Row0096Part18.hi_sum,
    Row0096Part19.hi_sum,
    Row0096Part20.hi_sum,
    Row0096Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (95 : Fin 1000) = true := by
  have hlo : (rowAt (95 : Fin 1000).val).lo = 0xa4bb2d9ab430adc8d14a6eb0a7bceae44fc043ed3b2b9cbfb274c3b4719725ecdb1c2a530ae1e620a68e3cd81c8bae9bfb90946635072fb7d8278bf048dd91d19078a1e6e6c10de4264f0a9185407d2c72821603d3da83b52faf09b048241fa387ea980c5b05793795ff162b18dc4883c8ca3d3fba210b2b9c036c953173c593ddd977c933099ce3ae837f5630e5ccc446bc367b79f126644d090b97dded9721d73781374ff94c42f19425a808954f319ff44691518083f7cbcec2382ba1a4a3bb095eddd1d18596c1572b105998f1bd4588edb98f55d3ac32803b4858ffea7990195f15dc718ff95a516a54ab82aaafc6b2f6517162bfe0059dceb5a6edd846787f02e0af3264b017e4cca5a90dc8d8df6aa13e6f527afe4c3cb4642e6fe3723bbee0e8fd6a0e98a5a9e9711f346f8096422f82a9ed08c2bb010167372f4cf8da23834d41243fb698aa266249254757cd885c48014922f8962536c1242b29cfa48176a6adb57eee5990437db7b0927f689b0ec147b77b0e5788a68d88f300b52faaed96c654577c5139d98c9dcceab00da0e7105cc30f48b867a4b6674abcc4f527961a19937656969a0f0af61f00594c := by decide +kernel
  have hden : bracketDen (focusAt (95 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa4bb2d9ab430adc8d14a6eb0a7bceae44fc043ed3b2b9cbfb274c3b4719725ecdb1c2a530ae1e620a68e3cd81c8bae9bfb90946635072fb7d8278bf048dd91d19078a1e6e6c10de4264f0a9185407d2c72821603d3da83b52faf09b048241fa387ea980c5b05793795ff162b18dc4883c8ca3d3fba210b2b9c036c953173c593ddd977c933099ce3ae837f5630e5ccc446bc367b79f126644d090b97dded9721d73781374ff94c42f19425a808954f319ff44691518083f7cbcec2382ba1a4a3bb095eddd1d18596c1572b105998f1bd4588edb98f55d3ac32803b4858ffea7990195f15dc718ff95a516a54ab82aaafc6b2f6517162bfe0059dceb5a6edd846787f02e0af3264b017e4cca5a90dc8d8df6aa13e6f527afe4c3cb4642e6fe3723bbee0e8fd6a0e98a5a9e9711f346f8096422f82a9ed08c2bb010167372f4cf8da23834d41243fb698aa266249254757cd885c48014922f8962536c1242b29cfa48176a6adb57eee5990437db7b0927f689b0ec147b77b0e5788a68d88f300b52faaed96c654577c5139d98c9dcceab00da0e7105cc30f48b867a4b6674abcc4f527961a19937656969a0f0af61f00594c : ℤ) + 5 = 0xa4bb2d9ab430adc8d14a6eb0a7bceae44fc043ed3b2b9cbfb274c3b4719725ecdb1c2a530ae1e620a68e3cd81c8bae9bfb90946635072fb7d8278bf048dd91d19078a1e6e6c10de4264f0a9185407d2c72821603d3da83b52faf09b048241fa387ea980c5b05793795ff162b18dc4883c8ca3d3fba210b2b9c036c953173c593ddd977c933099ce3ae837f5630e5ccc446bc367b79f126644d090b97dded9721d73781374ff94c42f19425a808954f319ff44691518083f7cbcec2382ba1a4a3bb095eddd1d18596c1572b105998f1bd4588edb98f55d3ac32803b4858ffea7990195f15dc718ff95a516a54ab82aaafc6b2f6517162bfe0059dceb5a6edd846787f02e0af3264b017e4cca5a90dc8d8df6aa13e6f527afe4c3cb4642e6fe3723bbee0e8fd6a0e98a5a9e9711f346f8096422f82a9ed08c2bb010167372f4cf8da23834d41243fb698aa266249254757cd885c48014922f8962536c1242b29cfa48176a6adb57eee5990437db7b0927f689b0ec147b77b0e5788a68d88f300b52faaed96c654577c5139d98c9dcceab00da0e7105cc30f48b867a4b6674abcc4f527961a19937656969a0f0af61f005951 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0096 :
    betaHardy (catalogLo (95 : Fin 1000)) * betaHardy (catalogHi (95 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
