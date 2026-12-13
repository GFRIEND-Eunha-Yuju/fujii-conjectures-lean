import Fujii.HardyHigh.Row0110Part00
import Fujii.HardyHigh.Row0110Part01
import Fujii.HardyHigh.Row0110Part02
import Fujii.HardyHigh.Row0110Part03
import Fujii.HardyHigh.Row0110Part04
import Fujii.HardyHigh.Row0110Part05
import Fujii.HardyHigh.Row0110Part06
import Fujii.HardyHigh.Row0110Part07
import Fujii.HardyHigh.Row0110Part08
import Fujii.HardyHigh.Row0110Part09
import Fujii.HardyHigh.Row0110Part10
import Fujii.HardyHigh.Row0110Part11
import Fujii.HardyHigh.Row0110Part12
import Fujii.HardyHigh.Row0110Part13
import Fujii.HardyHigh.Row0110Part14
import Fujii.HardyHigh.Row0110Part15
import Fujii.HardyHigh.Row0110Part16
import Fujii.HardyHigh.Row0110Part17
import Fujii.HardyHigh.Row0110Part18
import Fujii.HardyHigh.Row0110Part19
import Fujii.HardyHigh.Row0110Part20
import Fujii.HardyHigh.Row0110Part21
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
  ⟨highNodesPart00, Row0110Part00.lo⟩,
  ⟨highNodesPart01, Row0110Part01.lo⟩,
  ⟨highNodesPart02, Row0110Part02.lo⟩,
  ⟨highNodesPart03, Row0110Part03.lo⟩,
  ⟨highNodesPart04, Row0110Part04.lo⟩,
  ⟨highNodesPart05, Row0110Part05.lo⟩,
  ⟨highNodesPart06, Row0110Part06.lo⟩,
  ⟨highNodesPart07, Row0110Part07.lo⟩,
  ⟨highNodesPart08, Row0110Part08.lo⟩,
  ⟨highNodesPart09, Row0110Part09.lo⟩,
  ⟨highNodesPart10, Row0110Part10.lo⟩,
  ⟨highNodesPart11, Row0110Part11.lo⟩,
  ⟨highNodesPart12, Row0110Part12.lo⟩,
  ⟨highNodesPart13, Row0110Part13.lo⟩,
  ⟨highNodesPart14, Row0110Part14.lo⟩,
  ⟨highNodesPart15, Row0110Part15.lo⟩,
  ⟨highNodesPart16, Row0110Part16.lo⟩,
  ⟨highNodesPart17, Row0110Part17.lo⟩,
  ⟨highNodesPart18, Row0110Part18.lo⟩,
  ⟨highNodesPart19, Row0110Part19.lo⟩,
  ⟨highNodesPart20, Row0110Part20.lo⟩,
  ⟨highNodesPart21, Row0110Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb6eab15446ee271190b9437d14cfaf76ebe41c22d6565a20e57b6915619785646b1ac215e4b0310c78017f669c6b1a0d6e3a1e0bc967e3f2612ec41359fb2b73a71da681cd56bef078a75111a68e9cc96b1bebdb8c95f2a36e575a62adc1bc03cafe009b7113c8fe249a7868df13904e3c3abb3cfff8d1f8cd1d45cccf5a745b368775a67690c74898ffc0db14dd7a0e6f46fd1eedefc9f7db636932dea0b7052f71d32fcc0b6360ea25c51672b4eb3a4443f3dc82b2b9630256eaa5b8e9c207596b0e36910820df3d39f0d792cd2233192951ad07daf5f75790561342917434e6284bcc479e0ecda9443281d51363ec6ccd25820da13e67dc84a4317e2eb2dcf49f5d2aef5865bbe26988946475aa6271c712ec1461cae60c49a12de47c766f80458b00769af4be3ce8b863f01f789be3f0b093625582e01a7160563bb2710ea3ee0f98531b39cc5d25dac0f190302edbacdc54ab8f768d939662a5d3eafd99619cf61608307734a03cff9d0ff96ecdc06e3886da739cd7aba46e6a963360f8888b179b97009f20877f78dea5b9c5767592b624cd228025cfb520f1761959114059456672f1edbb06a5c0a861c677ed58 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0110Part00.lo_sum,
    Row0110Part01.lo_sum,
    Row0110Part02.lo_sum,
    Row0110Part03.lo_sum,
    Row0110Part04.lo_sum,
    Row0110Part05.lo_sum,
    Row0110Part06.lo_sum,
    Row0110Part07.lo_sum,
    Row0110Part08.lo_sum,
    Row0110Part09.lo_sum,
    Row0110Part10.lo_sum,
    Row0110Part11.lo_sum,
    Row0110Part12.lo_sum,
    Row0110Part13.lo_sum,
    Row0110Part14.lo_sum,
    Row0110Part15.lo_sum,
    Row0110Part16.lo_sum,
    Row0110Part17.lo_sum,
    Row0110Part18.lo_sum,
    Row0110Part19.lo_sum,
    Row0110Part20.lo_sum,
    Row0110Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0110Part00.hi⟩,
  ⟨highNodesPart01, Row0110Part01.hi⟩,
  ⟨highNodesPart02, Row0110Part02.hi⟩,
  ⟨highNodesPart03, Row0110Part03.hi⟩,
  ⟨highNodesPart04, Row0110Part04.hi⟩,
  ⟨highNodesPart05, Row0110Part05.hi⟩,
  ⟨highNodesPart06, Row0110Part06.hi⟩,
  ⟨highNodesPart07, Row0110Part07.hi⟩,
  ⟨highNodesPart08, Row0110Part08.hi⟩,
  ⟨highNodesPart09, Row0110Part09.hi⟩,
  ⟨highNodesPart10, Row0110Part10.hi⟩,
  ⟨highNodesPart11, Row0110Part11.hi⟩,
  ⟨highNodesPart12, Row0110Part12.hi⟩,
  ⟨highNodesPart13, Row0110Part13.hi⟩,
  ⟨highNodesPart14, Row0110Part14.hi⟩,
  ⟨highNodesPart15, Row0110Part15.hi⟩,
  ⟨highNodesPart16, Row0110Part16.hi⟩,
  ⟨highNodesPart17, Row0110Part17.hi⟩,
  ⟨highNodesPart18, Row0110Part18.hi⟩,
  ⟨highNodesPart19, Row0110Part19.hi⟩,
  ⟨highNodesPart20, Row0110Part20.hi⟩,
  ⟨highNodesPart21, Row0110Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb6eab15446ee271190b9437d14cfaf76ebe41c22d6565a20e57b6915619785646b1ac215e4b0310c78017f669c6b1a0d6e3a1e0bc967e3f2612ec41359fb2b73a71da681cd56bef078a75111a68e9cc96b1bebdb8c95f2a36e575a62adc1bc03cafe009b7113c8fe249a7868df13904e3c3abb3cfff8d1f8cd1d45cccf5a745b368775a67690c74898ffc0db14dd7a0e6f46fd1eedefc9f7db636932dea0b7052f71d32fcc0b6360ea25c51672b4eb3a4443f3dc82b2b9630256eaa5b8e9c207596b0e36910820df3d39f0d792cd2233192951ad07daf5f75790561342917434e6284bcc479e0ecda9443281d51363ec6ccd25820da13e67dc84a4317e2eb2dcf49f5d2aef5865bbe26988946475aa6271c712ec1461cae60c49a12de47c766f80458b00769af4be3ce8b863f01f789be3f0b093625582e01a7160563bb2710ea3ee0f98531b39cc5d25dac0f190302edbacdc54ab8f768d939662a5d3eafd99619cf61608307734a03cff9d0ff96ecdc06e3886da739cd7aba46e6a963360f8888b179b97009f20877f78dea5b9c5767592b624cd228025cfb520f1761959114059456672f1edbb06a5c0a861c677ed5d (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0110Part00.hi_sum,
    Row0110Part01.hi_sum,
    Row0110Part02.hi_sum,
    Row0110Part03.hi_sum,
    Row0110Part04.hi_sum,
    Row0110Part05.hi_sum,
    Row0110Part06.hi_sum,
    Row0110Part07.hi_sum,
    Row0110Part08.hi_sum,
    Row0110Part09.hi_sum,
    Row0110Part10.hi_sum,
    Row0110Part11.hi_sum,
    Row0110Part12.hi_sum,
    Row0110Part13.hi_sum,
    Row0110Part14.hi_sum,
    Row0110Part15.hi_sum,
    Row0110Part16.hi_sum,
    Row0110Part17.hi_sum,
    Row0110Part18.hi_sum,
    Row0110Part19.hi_sum,
    Row0110Part20.hi_sum,
    Row0110Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (109 : Fin 1000) = true := by
  have hlo : (rowAt (109 : Fin 1000).val).lo = 0xb6eab15446ee271190b9437d14cfaf76ebe41c22d6565a20e57b6915619785646b1ac215e4b0310c78017f669c6b1a0d6e3a1e0bc967e3f2612ec41359fb2b73a71da681cd56bef078a75111a68e9cc96b1bebdb8c95f2a36e575a62adc1bc03cafe009b7113c8fe249a7868df13904e3c3abb3cfff8d1f8cd1d45cccf5a745b368775a67690c74898ffc0db14dd7a0e6f46fd1eedefc9f7db636932dea0b7052f71d32fcc0b6360ea25c51672b4eb3a4443f3dc82b2b9630256eaa5b8e9c207596b0e36910820df3d39f0d792cd2233192951ad07daf5f75790561342917434e6284bcc479e0ecda9443281d51363ec6ccd25820da13e67dc84a4317e2eb2dcf49f5d2aef5865bbe26988946475aa6271c712ec1461cae60c49a12de47c766f80458b00769af4be3ce8b863f01f789be3f0b093625582e01a7160563bb2710ea3ee0f98531b39cc5d25dac0f190302edbacdc54ab8f768d939662a5d3eafd99619cf61608307734a03cff9d0ff96ecdc06e3886da739cd7aba46e6a963360f8888b179b97009f20877f78dea5b9c5767592b624cd228025cfb520f1761959114059456672f1edbb06a5c0a861c677ed58 := by decide +kernel
  have hden : bracketDen (focusAt (109 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb6eab15446ee271190b9437d14cfaf76ebe41c22d6565a20e57b6915619785646b1ac215e4b0310c78017f669c6b1a0d6e3a1e0bc967e3f2612ec41359fb2b73a71da681cd56bef078a75111a68e9cc96b1bebdb8c95f2a36e575a62adc1bc03cafe009b7113c8fe249a7868df13904e3c3abb3cfff8d1f8cd1d45cccf5a745b368775a67690c74898ffc0db14dd7a0e6f46fd1eedefc9f7db636932dea0b7052f71d32fcc0b6360ea25c51672b4eb3a4443f3dc82b2b9630256eaa5b8e9c207596b0e36910820df3d39f0d792cd2233192951ad07daf5f75790561342917434e6284bcc479e0ecda9443281d51363ec6ccd25820da13e67dc84a4317e2eb2dcf49f5d2aef5865bbe26988946475aa6271c712ec1461cae60c49a12de47c766f80458b00769af4be3ce8b863f01f789be3f0b093625582e01a7160563bb2710ea3ee0f98531b39cc5d25dac0f190302edbacdc54ab8f768d939662a5d3eafd99619cf61608307734a03cff9d0ff96ecdc06e3886da739cd7aba46e6a963360f8888b179b97009f20877f78dea5b9c5767592b624cd228025cfb520f1761959114059456672f1edbb06a5c0a861c677ed58 : ℤ) + 5 = 0xb6eab15446ee271190b9437d14cfaf76ebe41c22d6565a20e57b6915619785646b1ac215e4b0310c78017f669c6b1a0d6e3a1e0bc967e3f2612ec41359fb2b73a71da681cd56bef078a75111a68e9cc96b1bebdb8c95f2a36e575a62adc1bc03cafe009b7113c8fe249a7868df13904e3c3abb3cfff8d1f8cd1d45cccf5a745b368775a67690c74898ffc0db14dd7a0e6f46fd1eedefc9f7db636932dea0b7052f71d32fcc0b6360ea25c51672b4eb3a4443f3dc82b2b9630256eaa5b8e9c207596b0e36910820df3d39f0d792cd2233192951ad07daf5f75790561342917434e6284bcc479e0ecda9443281d51363ec6ccd25820da13e67dc84a4317e2eb2dcf49f5d2aef5865bbe26988946475aa6271c712ec1461cae60c49a12de47c766f80458b00769af4be3ce8b863f01f789be3f0b093625582e01a7160563bb2710ea3ee0f98531b39cc5d25dac0f190302edbacdc54ab8f768d939662a5d3eafd99619cf61608307734a03cff9d0ff96ecdc06e3886da739cd7aba46e6a963360f8888b179b97009f20877f78dea5b9c5767592b624cd228025cfb520f1761959114059456672f1edbb06a5c0a861c677ed5d by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0110 :
    betaHardy (catalogLo (109 : Fin 1000)) * betaHardy (catalogHi (109 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
