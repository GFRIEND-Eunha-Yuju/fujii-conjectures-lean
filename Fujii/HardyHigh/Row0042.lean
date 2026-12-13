import Fujii.HardyHigh.Row0042Part00
import Fujii.HardyHigh.Row0042Part01
import Fujii.HardyHigh.Row0042Part02
import Fujii.HardyHigh.Row0042Part03
import Fujii.HardyHigh.Row0042Part04
import Fujii.HardyHigh.Row0042Part05
import Fujii.HardyHigh.Row0042Part06
import Fujii.HardyHigh.Row0042Part07
import Fujii.HardyHigh.Row0042Part08
import Fujii.HardyHigh.Row0042Part09
import Fujii.HardyHigh.Row0042Part10
import Fujii.HardyHigh.Row0042Part11
import Fujii.HardyHigh.Row0042Part12
import Fujii.HardyHigh.Row0042Part13
import Fujii.HardyHigh.Row0042Part14
import Fujii.HardyHigh.Row0042Part15
import Fujii.HardyHigh.Row0042Part16
import Fujii.HardyHigh.Row0042Part17
import Fujii.HardyHigh.Row0042Part18
import Fujii.HardyHigh.Row0042Part19
import Fujii.HardyHigh.Row0042Part20
import Fujii.HardyHigh.Row0042Part21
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
  ⟨highNodesPart00, Row0042Part00.lo⟩,
  ⟨highNodesPart01, Row0042Part01.lo⟩,
  ⟨highNodesPart02, Row0042Part02.lo⟩,
  ⟨highNodesPart03, Row0042Part03.lo⟩,
  ⟨highNodesPart04, Row0042Part04.lo⟩,
  ⟨highNodesPart05, Row0042Part05.lo⟩,
  ⟨highNodesPart06, Row0042Part06.lo⟩,
  ⟨highNodesPart07, Row0042Part07.lo⟩,
  ⟨highNodesPart08, Row0042Part08.lo⟩,
  ⟨highNodesPart09, Row0042Part09.lo⟩,
  ⟨highNodesPart10, Row0042Part10.lo⟩,
  ⟨highNodesPart11, Row0042Part11.lo⟩,
  ⟨highNodesPart12, Row0042Part12.lo⟩,
  ⟨highNodesPart13, Row0042Part13.lo⟩,
  ⟨highNodesPart14, Row0042Part14.lo⟩,
  ⟨highNodesPart15, Row0042Part15.lo⟩,
  ⟨highNodesPart16, Row0042Part16.lo⟩,
  ⟨highNodesPart17, Row0042Part17.lo⟩,
  ⟨highNodesPart18, Row0042Part18.lo⟩,
  ⟨highNodesPart19, Row0042Part19.lo⟩,
  ⟨highNodesPart20, Row0042Part20.lo⟩,
  ⟨highNodesPart21, Row0042Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x5693e1896b70234c51ef3674fa0524ec5db5829cae929b3f9f13598021259fca78e943afbb77b0816e75acab3c29dbe3259e463d5a9195278d7c86d0da12dcbc03826937e5e1eb542369bd7e92881a7d641a787d8c4366406cc001b2b3350c66485b3a3918e4f556544fc535bc26fd8fbfd38384cae063204fa145fe8cb2230fa54789d3f6323c6f6dc870b2fb9df559a2609a173f4a0bf565e6f4c437c03600895a98b31cc54c277b563dca6006da4c66e16baf1296f406faa5e14a3ba1bb4c6c35e967882819b33fae7bd3ff3814e7a0e26da17c6a777b4018bbfd0adcacbce71827544503bffcc34486a17d3f42883b54498c85d7997c905e624b5f1145d807adb7c963c23af2865215e28a30acb35e0193293ac240105be159efafbc63bfe920fd3a530521cbaf2953444d58ecd6ee2f5eed86dc7f2dc06fb753e2c31fb5b8858a8ed5f00194075605a14651a8c2e0d5e3a7091dc73ac92f96206ce6ed02334100e6d42704938eafe5a6aac824dd48e2637cb3f9b4f00fca963e280a6caf9911776bb59d741f4ddf4b5476e2e2dce2f7b1c18c075bb30a7d785fdca6b698bdfe48daf250f092e472842f9c3811b55e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0042Part00.lo_sum,
    Row0042Part01.lo_sum,
    Row0042Part02.lo_sum,
    Row0042Part03.lo_sum,
    Row0042Part04.lo_sum,
    Row0042Part05.lo_sum,
    Row0042Part06.lo_sum,
    Row0042Part07.lo_sum,
    Row0042Part08.lo_sum,
    Row0042Part09.lo_sum,
    Row0042Part10.lo_sum,
    Row0042Part11.lo_sum,
    Row0042Part12.lo_sum,
    Row0042Part13.lo_sum,
    Row0042Part14.lo_sum,
    Row0042Part15.lo_sum,
    Row0042Part16.lo_sum,
    Row0042Part17.lo_sum,
    Row0042Part18.lo_sum,
    Row0042Part19.lo_sum,
    Row0042Part20.lo_sum,
    Row0042Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0042Part00.hi⟩,
  ⟨highNodesPart01, Row0042Part01.hi⟩,
  ⟨highNodesPart02, Row0042Part02.hi⟩,
  ⟨highNodesPart03, Row0042Part03.hi⟩,
  ⟨highNodesPart04, Row0042Part04.hi⟩,
  ⟨highNodesPart05, Row0042Part05.hi⟩,
  ⟨highNodesPart06, Row0042Part06.hi⟩,
  ⟨highNodesPart07, Row0042Part07.hi⟩,
  ⟨highNodesPart08, Row0042Part08.hi⟩,
  ⟨highNodesPart09, Row0042Part09.hi⟩,
  ⟨highNodesPart10, Row0042Part10.hi⟩,
  ⟨highNodesPart11, Row0042Part11.hi⟩,
  ⟨highNodesPart12, Row0042Part12.hi⟩,
  ⟨highNodesPart13, Row0042Part13.hi⟩,
  ⟨highNodesPart14, Row0042Part14.hi⟩,
  ⟨highNodesPart15, Row0042Part15.hi⟩,
  ⟨highNodesPart16, Row0042Part16.hi⟩,
  ⟨highNodesPart17, Row0042Part17.hi⟩,
  ⟨highNodesPart18, Row0042Part18.hi⟩,
  ⟨highNodesPart19, Row0042Part19.hi⟩,
  ⟨highNodesPart20, Row0042Part20.hi⟩,
  ⟨highNodesPart21, Row0042Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x5693e1896b70234c51ef3674fa0524ec5db5829cae929b3f9f13598021259fca78e943afbb77b0816e75acab3c29dbe3259e463d5a9195278d7c86d0da12dcbc03826937e5e1eb542369bd7e92881a7d641a787d8c4366406cc001b2b3350c66485b3a3918e4f556544fc535bc26fd8fbfd38384cae063204fa145fe8cb2230fa54789d3f6323c6f6dc870b2fb9df559a2609a173f4a0bf565e6f4c437c03600895a98b31cc54c277b563dca6006da4c66e16baf1296f406faa5e14a3ba1bb4c6c35e967882819b33fae7bd3ff3814e7a0e26da17c6a777b4018bbfd0adcacbce71827544503bffcc34486a17d3f42883b54498c85d7997c905e624b5f1145d807adb7c963c23af2865215e28a30acb35e0193293ac240105be159efafbc63bfe920fd3a530521cbaf2953444d58ecd6ee2f5eed86dc7f2dc06fb753e2c31fb5b8858a8ed5f00194075605a14651a8c2e0d5e3a7091dc73ac92f96206ce6ed02334100e6d42704938eafe5a6aac824dd48e2637cb3f9b4f00fca963e280a6caf9911776bb59d741f4ddf4b5476e2e2dce2f7b1c18c075bb30a7d785fdca6b698bdfe48daf250f092e472842f9c3811b563 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0042Part00.hi_sum,
    Row0042Part01.hi_sum,
    Row0042Part02.hi_sum,
    Row0042Part03.hi_sum,
    Row0042Part04.hi_sum,
    Row0042Part05.hi_sum,
    Row0042Part06.hi_sum,
    Row0042Part07.hi_sum,
    Row0042Part08.hi_sum,
    Row0042Part09.hi_sum,
    Row0042Part10.hi_sum,
    Row0042Part11.hi_sum,
    Row0042Part12.hi_sum,
    Row0042Part13.hi_sum,
    Row0042Part14.hi_sum,
    Row0042Part15.hi_sum,
    Row0042Part16.hi_sum,
    Row0042Part17.hi_sum,
    Row0042Part18.hi_sum,
    Row0042Part19.hi_sum,
    Row0042Part20.hi_sum,
    Row0042Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (41 : Fin 1000) = true := by
  have hlo : (rowAt (41 : Fin 1000).val).lo = 0x5693e1896b70234c51ef3674fa0524ec5db5829cae929b3f9f13598021259fca78e943afbb77b0816e75acab3c29dbe3259e463d5a9195278d7c86d0da12dcbc03826937e5e1eb542369bd7e92881a7d641a787d8c4366406cc001b2b3350c66485b3a3918e4f556544fc535bc26fd8fbfd38384cae063204fa145fe8cb2230fa54789d3f6323c6f6dc870b2fb9df559a2609a173f4a0bf565e6f4c437c03600895a98b31cc54c277b563dca6006da4c66e16baf1296f406faa5e14a3ba1bb4c6c35e967882819b33fae7bd3ff3814e7a0e26da17c6a777b4018bbfd0adcacbce71827544503bffcc34486a17d3f42883b54498c85d7997c905e624b5f1145d807adb7c963c23af2865215e28a30acb35e0193293ac240105be159efafbc63bfe920fd3a530521cbaf2953444d58ecd6ee2f5eed86dc7f2dc06fb753e2c31fb5b8858a8ed5f00194075605a14651a8c2e0d5e3a7091dc73ac92f96206ce6ed02334100e6d42704938eafe5a6aac824dd48e2637cb3f9b4f00fca963e280a6caf9911776bb59d741f4ddf4b5476e2e2dce2f7b1c18c075bb30a7d785fdca6b698bdfe48daf250f092e472842f9c3811b55e := by decide +kernel
  have hden : bracketDen (focusAt (41 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x5693e1896b70234c51ef3674fa0524ec5db5829cae929b3f9f13598021259fca78e943afbb77b0816e75acab3c29dbe3259e463d5a9195278d7c86d0da12dcbc03826937e5e1eb542369bd7e92881a7d641a787d8c4366406cc001b2b3350c66485b3a3918e4f556544fc535bc26fd8fbfd38384cae063204fa145fe8cb2230fa54789d3f6323c6f6dc870b2fb9df559a2609a173f4a0bf565e6f4c437c03600895a98b31cc54c277b563dca6006da4c66e16baf1296f406faa5e14a3ba1bb4c6c35e967882819b33fae7bd3ff3814e7a0e26da17c6a777b4018bbfd0adcacbce71827544503bffcc34486a17d3f42883b54498c85d7997c905e624b5f1145d807adb7c963c23af2865215e28a30acb35e0193293ac240105be159efafbc63bfe920fd3a530521cbaf2953444d58ecd6ee2f5eed86dc7f2dc06fb753e2c31fb5b8858a8ed5f00194075605a14651a8c2e0d5e3a7091dc73ac92f96206ce6ed02334100e6d42704938eafe5a6aac824dd48e2637cb3f9b4f00fca963e280a6caf9911776bb59d741f4ddf4b5476e2e2dce2f7b1c18c075bb30a7d785fdca6b698bdfe48daf250f092e472842f9c3811b55e : ℤ) + 5 = 0x5693e1896b70234c51ef3674fa0524ec5db5829cae929b3f9f13598021259fca78e943afbb77b0816e75acab3c29dbe3259e463d5a9195278d7c86d0da12dcbc03826937e5e1eb542369bd7e92881a7d641a787d8c4366406cc001b2b3350c66485b3a3918e4f556544fc535bc26fd8fbfd38384cae063204fa145fe8cb2230fa54789d3f6323c6f6dc870b2fb9df559a2609a173f4a0bf565e6f4c437c03600895a98b31cc54c277b563dca6006da4c66e16baf1296f406faa5e14a3ba1bb4c6c35e967882819b33fae7bd3ff3814e7a0e26da17c6a777b4018bbfd0adcacbce71827544503bffcc34486a17d3f42883b54498c85d7997c905e624b5f1145d807adb7c963c23af2865215e28a30acb35e0193293ac240105be159efafbc63bfe920fd3a530521cbaf2953444d58ecd6ee2f5eed86dc7f2dc06fb753e2c31fb5b8858a8ed5f00194075605a14651a8c2e0d5e3a7091dc73ac92f96206ce6ed02334100e6d42704938eafe5a6aac824dd48e2637cb3f9b4f00fca963e280a6caf9911776bb59d741f4ddf4b5476e2e2dce2f7b1c18c075bb30a7d785fdca6b698bdfe48daf250f092e472842f9c3811b563 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0042 :
    betaHardy (catalogLo (41 : Fin 1000)) * betaHardy (catalogHi (41 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
