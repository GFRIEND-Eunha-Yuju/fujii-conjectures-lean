import Fujii.HardyHigh.Row0054Part00
import Fujii.HardyHigh.Row0054Part01
import Fujii.HardyHigh.Row0054Part02
import Fujii.HardyHigh.Row0054Part03
import Fujii.HardyHigh.Row0054Part04
import Fujii.HardyHigh.Row0054Part05
import Fujii.HardyHigh.Row0054Part06
import Fujii.HardyHigh.Row0054Part07
import Fujii.HardyHigh.Row0054Part08
import Fujii.HardyHigh.Row0054Part09
import Fujii.HardyHigh.Row0054Part10
import Fujii.HardyHigh.Row0054Part11
import Fujii.HardyHigh.Row0054Part12
import Fujii.HardyHigh.Row0054Part13
import Fujii.HardyHigh.Row0054Part14
import Fujii.HardyHigh.Row0054Part15
import Fujii.HardyHigh.Row0054Part16
import Fujii.HardyHigh.Row0054Part17
import Fujii.HardyHigh.Row0054Part18
import Fujii.HardyHigh.Row0054Part19
import Fujii.HardyHigh.Row0054Part20
import Fujii.HardyHigh.Row0054Part21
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
  ⟨highNodesPart00, Row0054Part00.lo⟩,
  ⟨highNodesPart01, Row0054Part01.lo⟩,
  ⟨highNodesPart02, Row0054Part02.lo⟩,
  ⟨highNodesPart03, Row0054Part03.lo⟩,
  ⟨highNodesPart04, Row0054Part04.lo⟩,
  ⟨highNodesPart05, Row0054Part05.lo⟩,
  ⟨highNodesPart06, Row0054Part06.lo⟩,
  ⟨highNodesPart07, Row0054Part07.lo⟩,
  ⟨highNodesPart08, Row0054Part08.lo⟩,
  ⟨highNodesPart09, Row0054Part09.lo⟩,
  ⟨highNodesPart10, Row0054Part10.lo⟩,
  ⟨highNodesPart11, Row0054Part11.lo⟩,
  ⟨highNodesPart12, Row0054Part12.lo⟩,
  ⟨highNodesPart13, Row0054Part13.lo⟩,
  ⟨highNodesPart14, Row0054Part14.lo⟩,
  ⟨highNodesPart15, Row0054Part15.lo⟩,
  ⟨highNodesPart16, Row0054Part16.lo⟩,
  ⟨highNodesPart17, Row0054Part17.lo⟩,
  ⟨highNodesPart18, Row0054Part18.lo⟩,
  ⟨highNodesPart19, Row0054Part19.lo⟩,
  ⟨highNodesPart20, Row0054Part20.lo⟩,
  ⟨highNodesPart21, Row0054Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6855512c29df29b5749035e498e62e6307fcc2423d8450f3c17292603c86e98df05acb4ad68113e8d729b4f759a52721bd15b2b40ebe31b3c0668125708d8aeb0f6aa85edf46f752c28782668d54a663a8e480eec0cfa4986575e3027b21c148758bd3b066109436afeca00d7a76de8f155f4dd6d6c2042886b8d45a945abf3532822f1fc83d969e1b69a51db06d36a4b546ea8c3ceed6fe1d00382e152ed5bab0296e5148f1419c16795e3fc0e9737133e88639cee92ac3540ad31abe4fce230622f7e523d6f05c80052b217701c5f9ce22e7666c70bd096cc0f9c065136d36f0ff30625c3584191d6553e37b6ee27cd6b9679252a8ce25cf2a1ebd01efe5a8245ff7768294387b2fef052e34cdf060e06bf81a8eb7827691476e1cb9a2fdd33a618f7e08ef487c4aa0a5c4071c396ebd1245953bd3ab5931462f9bf9e3ac9911d15433abc9903634b1f27f48a70d1ddfdb15656261d76d2c460395d36ad394a920b027a0ef871dec725d7cd3166e712c24b1d3ea96ed1d12e3de02a0a3dd1d782b75e9179b3d068193f54d6b00af27d0e020ce5df7bf0b687fb68c208965ae4e84e81aa1de6cd41c8ae05d1aa68e377b (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0054Part00.lo_sum,
    Row0054Part01.lo_sum,
    Row0054Part02.lo_sum,
    Row0054Part03.lo_sum,
    Row0054Part04.lo_sum,
    Row0054Part05.lo_sum,
    Row0054Part06.lo_sum,
    Row0054Part07.lo_sum,
    Row0054Part08.lo_sum,
    Row0054Part09.lo_sum,
    Row0054Part10.lo_sum,
    Row0054Part11.lo_sum,
    Row0054Part12.lo_sum,
    Row0054Part13.lo_sum,
    Row0054Part14.lo_sum,
    Row0054Part15.lo_sum,
    Row0054Part16.lo_sum,
    Row0054Part17.lo_sum,
    Row0054Part18.lo_sum,
    Row0054Part19.lo_sum,
    Row0054Part20.lo_sum,
    Row0054Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0054Part00.hi⟩,
  ⟨highNodesPart01, Row0054Part01.hi⟩,
  ⟨highNodesPart02, Row0054Part02.hi⟩,
  ⟨highNodesPart03, Row0054Part03.hi⟩,
  ⟨highNodesPart04, Row0054Part04.hi⟩,
  ⟨highNodesPart05, Row0054Part05.hi⟩,
  ⟨highNodesPart06, Row0054Part06.hi⟩,
  ⟨highNodesPart07, Row0054Part07.hi⟩,
  ⟨highNodesPart08, Row0054Part08.hi⟩,
  ⟨highNodesPart09, Row0054Part09.hi⟩,
  ⟨highNodesPart10, Row0054Part10.hi⟩,
  ⟨highNodesPart11, Row0054Part11.hi⟩,
  ⟨highNodesPart12, Row0054Part12.hi⟩,
  ⟨highNodesPart13, Row0054Part13.hi⟩,
  ⟨highNodesPart14, Row0054Part14.hi⟩,
  ⟨highNodesPart15, Row0054Part15.hi⟩,
  ⟨highNodesPart16, Row0054Part16.hi⟩,
  ⟨highNodesPart17, Row0054Part17.hi⟩,
  ⟨highNodesPart18, Row0054Part18.hi⟩,
  ⟨highNodesPart19, Row0054Part19.hi⟩,
  ⟨highNodesPart20, Row0054Part20.hi⟩,
  ⟨highNodesPart21, Row0054Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6855512c29df29b5749035e498e62e6307fcc2423d8450f3c17292603c86e98df05acb4ad68113e8d729b4f759a52721bd15b2b40ebe31b3c0668125708d8aeb0f6aa85edf46f752c28782668d54a663a8e480eec0cfa4986575e3027b21c148758bd3b066109436afeca00d7a76de8f155f4dd6d6c2042886b8d45a945abf3532822f1fc83d969e1b69a51db06d36a4b546ea8c3ceed6fe1d00382e152ed5bab0296e5148f1419c16795e3fc0e9737133e88639cee92ac3540ad31abe4fce230622f7e523d6f05c80052b217701c5f9ce22e7666c70bd096cc0f9c065136d36f0ff30625c3584191d6553e37b6ee27cd6b9679252a8ce25cf2a1ebd01efe5a8245ff7768294387b2fef052e34cdf060e06bf81a8eb7827691476e1cb9a2fdd33a618f7e08ef487c4aa0a5c4071c396ebd1245953bd3ab5931462f9bf9e3ac9911d15433abc9903634b1f27f48a70d1ddfdb15656261d76d2c460395d36ad394a920b027a0ef871dec725d7cd3166e712c24b1d3ea96ed1d12e3de02a0a3dd1d782b75e9179b3d068193f54d6b00af27d0e020ce5df7bf0b687fb68c208965ae4e84e81aa1de6cd41c8ae05d1aa68e3780 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0054Part00.hi_sum,
    Row0054Part01.hi_sum,
    Row0054Part02.hi_sum,
    Row0054Part03.hi_sum,
    Row0054Part04.hi_sum,
    Row0054Part05.hi_sum,
    Row0054Part06.hi_sum,
    Row0054Part07.hi_sum,
    Row0054Part08.hi_sum,
    Row0054Part09.hi_sum,
    Row0054Part10.hi_sum,
    Row0054Part11.hi_sum,
    Row0054Part12.hi_sum,
    Row0054Part13.hi_sum,
    Row0054Part14.hi_sum,
    Row0054Part15.hi_sum,
    Row0054Part16.hi_sum,
    Row0054Part17.hi_sum,
    Row0054Part18.hi_sum,
    Row0054Part19.hi_sum,
    Row0054Part20.hi_sum,
    Row0054Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (53 : Fin 1000) = true := by
  have hlo : (rowAt (53 : Fin 1000).val).lo = 0x6855512c29df29b5749035e498e62e6307fcc2423d8450f3c17292603c86e98df05acb4ad68113e8d729b4f759a52721bd15b2b40ebe31b3c0668125708d8aeb0f6aa85edf46f752c28782668d54a663a8e480eec0cfa4986575e3027b21c148758bd3b066109436afeca00d7a76de8f155f4dd6d6c2042886b8d45a945abf3532822f1fc83d969e1b69a51db06d36a4b546ea8c3ceed6fe1d00382e152ed5bab0296e5148f1419c16795e3fc0e9737133e88639cee92ac3540ad31abe4fce230622f7e523d6f05c80052b217701c5f9ce22e7666c70bd096cc0f9c065136d36f0ff30625c3584191d6553e37b6ee27cd6b9679252a8ce25cf2a1ebd01efe5a8245ff7768294387b2fef052e34cdf060e06bf81a8eb7827691476e1cb9a2fdd33a618f7e08ef487c4aa0a5c4071c396ebd1245953bd3ab5931462f9bf9e3ac9911d15433abc9903634b1f27f48a70d1ddfdb15656261d76d2c460395d36ad394a920b027a0ef871dec725d7cd3166e712c24b1d3ea96ed1d12e3de02a0a3dd1d782b75e9179b3d068193f54d6b00af27d0e020ce5df7bf0b687fb68c208965ae4e84e81aa1de6cd41c8ae05d1aa68e377b := by decide +kernel
  have hden : bracketDen (focusAt (53 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6855512c29df29b5749035e498e62e6307fcc2423d8450f3c17292603c86e98df05acb4ad68113e8d729b4f759a52721bd15b2b40ebe31b3c0668125708d8aeb0f6aa85edf46f752c28782668d54a663a8e480eec0cfa4986575e3027b21c148758bd3b066109436afeca00d7a76de8f155f4dd6d6c2042886b8d45a945abf3532822f1fc83d969e1b69a51db06d36a4b546ea8c3ceed6fe1d00382e152ed5bab0296e5148f1419c16795e3fc0e9737133e88639cee92ac3540ad31abe4fce230622f7e523d6f05c80052b217701c5f9ce22e7666c70bd096cc0f9c065136d36f0ff30625c3584191d6553e37b6ee27cd6b9679252a8ce25cf2a1ebd01efe5a8245ff7768294387b2fef052e34cdf060e06bf81a8eb7827691476e1cb9a2fdd33a618f7e08ef487c4aa0a5c4071c396ebd1245953bd3ab5931462f9bf9e3ac9911d15433abc9903634b1f27f48a70d1ddfdb15656261d76d2c460395d36ad394a920b027a0ef871dec725d7cd3166e712c24b1d3ea96ed1d12e3de02a0a3dd1d782b75e9179b3d068193f54d6b00af27d0e020ce5df7bf0b687fb68c208965ae4e84e81aa1de6cd41c8ae05d1aa68e377b : ℤ) + 5 = 0x6855512c29df29b5749035e498e62e6307fcc2423d8450f3c17292603c86e98df05acb4ad68113e8d729b4f759a52721bd15b2b40ebe31b3c0668125708d8aeb0f6aa85edf46f752c28782668d54a663a8e480eec0cfa4986575e3027b21c148758bd3b066109436afeca00d7a76de8f155f4dd6d6c2042886b8d45a945abf3532822f1fc83d969e1b69a51db06d36a4b546ea8c3ceed6fe1d00382e152ed5bab0296e5148f1419c16795e3fc0e9737133e88639cee92ac3540ad31abe4fce230622f7e523d6f05c80052b217701c5f9ce22e7666c70bd096cc0f9c065136d36f0ff30625c3584191d6553e37b6ee27cd6b9679252a8ce25cf2a1ebd01efe5a8245ff7768294387b2fef052e34cdf060e06bf81a8eb7827691476e1cb9a2fdd33a618f7e08ef487c4aa0a5c4071c396ebd1245953bd3ab5931462f9bf9e3ac9911d15433abc9903634b1f27f48a70d1ddfdb15656261d76d2c460395d36ad394a920b027a0ef871dec725d7cd3166e712c24b1d3ea96ed1d12e3de02a0a3dd1d782b75e9179b3d068193f54d6b00af27d0e020ce5df7bf0b687fb68c208965ae4e84e81aa1de6cd41c8ae05d1aa68e3780 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0054 :
    betaHardy (catalogLo (53 : Fin 1000)) * betaHardy (catalogHi (53 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
