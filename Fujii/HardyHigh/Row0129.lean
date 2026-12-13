import Fujii.HardyHigh.Row0129Part00
import Fujii.HardyHigh.Row0129Part01
import Fujii.HardyHigh.Row0129Part02
import Fujii.HardyHigh.Row0129Part03
import Fujii.HardyHigh.Row0129Part04
import Fujii.HardyHigh.Row0129Part05
import Fujii.HardyHigh.Row0129Part06
import Fujii.HardyHigh.Row0129Part07
import Fujii.HardyHigh.Row0129Part08
import Fujii.HardyHigh.Row0129Part09
import Fujii.HardyHigh.Row0129Part10
import Fujii.HardyHigh.Row0129Part11
import Fujii.HardyHigh.Row0129Part12
import Fujii.HardyHigh.Row0129Part13
import Fujii.HardyHigh.Row0129Part14
import Fujii.HardyHigh.Row0129Part15
import Fujii.HardyHigh.Row0129Part16
import Fujii.HardyHigh.Row0129Part17
import Fujii.HardyHigh.Row0129Part18
import Fujii.HardyHigh.Row0129Part19
import Fujii.HardyHigh.Row0129Part20
import Fujii.HardyHigh.Row0129Part21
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
  ⟨highNodesPart00, Row0129Part00.lo⟩,
  ⟨highNodesPart01, Row0129Part01.lo⟩,
  ⟨highNodesPart02, Row0129Part02.lo⟩,
  ⟨highNodesPart03, Row0129Part03.lo⟩,
  ⟨highNodesPart04, Row0129Part04.lo⟩,
  ⟨highNodesPart05, Row0129Part05.lo⟩,
  ⟨highNodesPart06, Row0129Part06.lo⟩,
  ⟨highNodesPart07, Row0129Part07.lo⟩,
  ⟨highNodesPart08, Row0129Part08.lo⟩,
  ⟨highNodesPart09, Row0129Part09.lo⟩,
  ⟨highNodesPart10, Row0129Part10.lo⟩,
  ⟨highNodesPart11, Row0129Part11.lo⟩,
  ⟨highNodesPart12, Row0129Part12.lo⟩,
  ⟨highNodesPart13, Row0129Part13.lo⟩,
  ⟨highNodesPart14, Row0129Part14.lo⟩,
  ⟨highNodesPart15, Row0129Part15.lo⟩,
  ⟨highNodesPart16, Row0129Part16.lo⟩,
  ⟨highNodesPart17, Row0129Part17.lo⟩,
  ⟨highNodesPart18, Row0129Part18.lo⟩,
  ⟨highNodesPart19, Row0129Part19.lo⟩,
  ⟨highNodesPart20, Row0129Part20.lo⟩,
  ⟨highNodesPart21, Row0129Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xcf513fa69131f7902f15651f9eea7e91e6c138b1525e79b8bf85701c70bbc248d13566d4389d0e5ae4ba6368aef05993cffda00cb49b0f977175f9807f72b722ad148234941752b56493363eb58f216129a0b5d08855c1affee4759576fdd11a4bff3481e13f6c160eb532b5963b9ce367b074b0f63059595fe7c3c97695b445bd5ee4d2702e49dd2da959fb72f4e85161e3dc515c2535b148ff28c936f339f7e36dae711bfa06bbe5d457d46a8ca64c03e83df72d15693479d335475a569e4dd2ba5338663326fbaa750a68f0419c34ccd60191c36bb606c3c88316e16c879bbafa614f47481523b9dd5ebd36a41f3489292c021e2269a6ff4287415ceb08b95a825110ee56167943df9eefd10fbb156246b8d4c2e6c87322e67b23ef8b428ebeee50a93044260a9e6d525047bdc49ef8509f92bf42b3aa299d766bd3340732f46e8ff2c22149a51a338116df24c4b533e933e72837dc28ed5d8b577e49a1e588710269d7e768a0ef04f58a5a0a51e1b77b4e8f3b6b0891f1c0b14a0f27ccf707f609113d2814e2df2ca3b7f36f11dab73252e01561db671e810027bd553e34b4036a52f6ae6203e8c543bb5e65de0046 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0129Part00.lo_sum,
    Row0129Part01.lo_sum,
    Row0129Part02.lo_sum,
    Row0129Part03.lo_sum,
    Row0129Part04.lo_sum,
    Row0129Part05.lo_sum,
    Row0129Part06.lo_sum,
    Row0129Part07.lo_sum,
    Row0129Part08.lo_sum,
    Row0129Part09.lo_sum,
    Row0129Part10.lo_sum,
    Row0129Part11.lo_sum,
    Row0129Part12.lo_sum,
    Row0129Part13.lo_sum,
    Row0129Part14.lo_sum,
    Row0129Part15.lo_sum,
    Row0129Part16.lo_sum,
    Row0129Part17.lo_sum,
    Row0129Part18.lo_sum,
    Row0129Part19.lo_sum,
    Row0129Part20.lo_sum,
    Row0129Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0129Part00.hi⟩,
  ⟨highNodesPart01, Row0129Part01.hi⟩,
  ⟨highNodesPart02, Row0129Part02.hi⟩,
  ⟨highNodesPart03, Row0129Part03.hi⟩,
  ⟨highNodesPart04, Row0129Part04.hi⟩,
  ⟨highNodesPart05, Row0129Part05.hi⟩,
  ⟨highNodesPart06, Row0129Part06.hi⟩,
  ⟨highNodesPart07, Row0129Part07.hi⟩,
  ⟨highNodesPart08, Row0129Part08.hi⟩,
  ⟨highNodesPart09, Row0129Part09.hi⟩,
  ⟨highNodesPart10, Row0129Part10.hi⟩,
  ⟨highNodesPart11, Row0129Part11.hi⟩,
  ⟨highNodesPart12, Row0129Part12.hi⟩,
  ⟨highNodesPart13, Row0129Part13.hi⟩,
  ⟨highNodesPart14, Row0129Part14.hi⟩,
  ⟨highNodesPart15, Row0129Part15.hi⟩,
  ⟨highNodesPart16, Row0129Part16.hi⟩,
  ⟨highNodesPart17, Row0129Part17.hi⟩,
  ⟨highNodesPart18, Row0129Part18.hi⟩,
  ⟨highNodesPart19, Row0129Part19.hi⟩,
  ⟨highNodesPart20, Row0129Part20.hi⟩,
  ⟨highNodesPart21, Row0129Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xcf513fa69131f7902f15651f9eea7e91e6c138b1525e79b8bf85701c70bbc248d13566d4389d0e5ae4ba6368aef05993cffda00cb49b0f977175f9807f72b722ad148234941752b56493363eb58f216129a0b5d08855c1affee4759576fdd11a4bff3481e13f6c160eb532b5963b9ce367b074b0f63059595fe7c3c97695b445bd5ee4d2702e49dd2da959fb72f4e85161e3dc515c2535b148ff28c936f339f7e36dae711bfa06bbe5d457d46a8ca64c03e83df72d15693479d335475a569e4dd2ba5338663326fbaa750a68f0419c34ccd60191c36bb606c3c88316e16c879bbafa614f47481523b9dd5ebd36a41f3489292c021e2269a6ff4287415ceb08b95a825110ee56167943df9eefd10fbb156246b8d4c2e6c87322e67b23ef8b428ebeee50a93044260a9e6d525047bdc49ef8509f92bf42b3aa299d766bd3340732f46e8ff2c22149a51a338116df24c4b533e933e72837dc28ed5d8b577e49a1e588710269d7e768a0ef04f58a5a0a51e1b77b4e8f3b6b0891f1c0b14a0f27ccf707f609113d2814e2df2ca3b7f36f11dab73252e01561db671e810027bd553e34b4036a52f6ae6203e8c543bb5e65de004b (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0129Part00.hi_sum,
    Row0129Part01.hi_sum,
    Row0129Part02.hi_sum,
    Row0129Part03.hi_sum,
    Row0129Part04.hi_sum,
    Row0129Part05.hi_sum,
    Row0129Part06.hi_sum,
    Row0129Part07.hi_sum,
    Row0129Part08.hi_sum,
    Row0129Part09.hi_sum,
    Row0129Part10.hi_sum,
    Row0129Part11.hi_sum,
    Row0129Part12.hi_sum,
    Row0129Part13.hi_sum,
    Row0129Part14.hi_sum,
    Row0129Part15.hi_sum,
    Row0129Part16.hi_sum,
    Row0129Part17.hi_sum,
    Row0129Part18.hi_sum,
    Row0129Part19.hi_sum,
    Row0129Part20.hi_sum,
    Row0129Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (128 : Fin 1000) = true := by
  have hlo : (rowAt (128 : Fin 1000).val).lo = 0xcf513fa69131f7902f15651f9eea7e91e6c138b1525e79b8bf85701c70bbc248d13566d4389d0e5ae4ba6368aef05993cffda00cb49b0f977175f9807f72b722ad148234941752b56493363eb58f216129a0b5d08855c1affee4759576fdd11a4bff3481e13f6c160eb532b5963b9ce367b074b0f63059595fe7c3c97695b445bd5ee4d2702e49dd2da959fb72f4e85161e3dc515c2535b148ff28c936f339f7e36dae711bfa06bbe5d457d46a8ca64c03e83df72d15693479d335475a569e4dd2ba5338663326fbaa750a68f0419c34ccd60191c36bb606c3c88316e16c879bbafa614f47481523b9dd5ebd36a41f3489292c021e2269a6ff4287415ceb08b95a825110ee56167943df9eefd10fbb156246b8d4c2e6c87322e67b23ef8b428ebeee50a93044260a9e6d525047bdc49ef8509f92bf42b3aa299d766bd3340732f46e8ff2c22149a51a338116df24c4b533e933e72837dc28ed5d8b577e49a1e588710269d7e768a0ef04f58a5a0a51e1b77b4e8f3b6b0891f1c0b14a0f27ccf707f609113d2814e2df2ca3b7f36f11dab73252e01561db671e810027bd553e34b4036a52f6ae6203e8c543bb5e65de0046 := by decide +kernel
  have hden : bracketDen (focusAt (128 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xcf513fa69131f7902f15651f9eea7e91e6c138b1525e79b8bf85701c70bbc248d13566d4389d0e5ae4ba6368aef05993cffda00cb49b0f977175f9807f72b722ad148234941752b56493363eb58f216129a0b5d08855c1affee4759576fdd11a4bff3481e13f6c160eb532b5963b9ce367b074b0f63059595fe7c3c97695b445bd5ee4d2702e49dd2da959fb72f4e85161e3dc515c2535b148ff28c936f339f7e36dae711bfa06bbe5d457d46a8ca64c03e83df72d15693479d335475a569e4dd2ba5338663326fbaa750a68f0419c34ccd60191c36bb606c3c88316e16c879bbafa614f47481523b9dd5ebd36a41f3489292c021e2269a6ff4287415ceb08b95a825110ee56167943df9eefd10fbb156246b8d4c2e6c87322e67b23ef8b428ebeee50a93044260a9e6d525047bdc49ef8509f92bf42b3aa299d766bd3340732f46e8ff2c22149a51a338116df24c4b533e933e72837dc28ed5d8b577e49a1e588710269d7e768a0ef04f58a5a0a51e1b77b4e8f3b6b0891f1c0b14a0f27ccf707f609113d2814e2df2ca3b7f36f11dab73252e01561db671e810027bd553e34b4036a52f6ae6203e8c543bb5e65de0046 : ℤ) + 5 = 0xcf513fa69131f7902f15651f9eea7e91e6c138b1525e79b8bf85701c70bbc248d13566d4389d0e5ae4ba6368aef05993cffda00cb49b0f977175f9807f72b722ad148234941752b56493363eb58f216129a0b5d08855c1affee4759576fdd11a4bff3481e13f6c160eb532b5963b9ce367b074b0f63059595fe7c3c97695b445bd5ee4d2702e49dd2da959fb72f4e85161e3dc515c2535b148ff28c936f339f7e36dae711bfa06bbe5d457d46a8ca64c03e83df72d15693479d335475a569e4dd2ba5338663326fbaa750a68f0419c34ccd60191c36bb606c3c88316e16c879bbafa614f47481523b9dd5ebd36a41f3489292c021e2269a6ff4287415ceb08b95a825110ee56167943df9eefd10fbb156246b8d4c2e6c87322e67b23ef8b428ebeee50a93044260a9e6d525047bdc49ef8509f92bf42b3aa299d766bd3340732f46e8ff2c22149a51a338116df24c4b533e933e72837dc28ed5d8b577e49a1e588710269d7e768a0ef04f58a5a0a51e1b77b4e8f3b6b0891f1c0b14a0f27ccf707f609113d2814e2df2ca3b7f36f11dab73252e01561db671e810027bd553e34b4036a52f6ae6203e8c543bb5e65de004b by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0129 :
    betaHardy (catalogLo (128 : Fin 1000)) * betaHardy (catalogHi (128 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
