import Fujii.HardyHigh.Row0130Part00
import Fujii.HardyHigh.Row0130Part01
import Fujii.HardyHigh.Row0130Part02
import Fujii.HardyHigh.Row0130Part03
import Fujii.HardyHigh.Row0130Part04
import Fujii.HardyHigh.Row0130Part05
import Fujii.HardyHigh.Row0130Part06
import Fujii.HardyHigh.Row0130Part07
import Fujii.HardyHigh.Row0130Part08
import Fujii.HardyHigh.Row0130Part09
import Fujii.HardyHigh.Row0130Part10
import Fujii.HardyHigh.Row0130Part11
import Fujii.HardyHigh.Row0130Part12
import Fujii.HardyHigh.Row0130Part13
import Fujii.HardyHigh.Row0130Part14
import Fujii.HardyHigh.Row0130Part15
import Fujii.HardyHigh.Row0130Part16
import Fujii.HardyHigh.Row0130Part17
import Fujii.HardyHigh.Row0130Part18
import Fujii.HardyHigh.Row0130Part19
import Fujii.HardyHigh.Row0130Part20
import Fujii.HardyHigh.Row0130Part21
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
  ⟨highNodesPart00, Row0130Part00.lo⟩,
  ⟨highNodesPart01, Row0130Part01.lo⟩,
  ⟨highNodesPart02, Row0130Part02.lo⟩,
  ⟨highNodesPart03, Row0130Part03.lo⟩,
  ⟨highNodesPart04, Row0130Part04.lo⟩,
  ⟨highNodesPart05, Row0130Part05.lo⟩,
  ⟨highNodesPart06, Row0130Part06.lo⟩,
  ⟨highNodesPart07, Row0130Part07.lo⟩,
  ⟨highNodesPart08, Row0130Part08.lo⟩,
  ⟨highNodesPart09, Row0130Part09.lo⟩,
  ⟨highNodesPart10, Row0130Part10.lo⟩,
  ⟨highNodesPart11, Row0130Part11.lo⟩,
  ⟨highNodesPart12, Row0130Part12.lo⟩,
  ⟨highNodesPart13, Row0130Part13.lo⟩,
  ⟨highNodesPart14, Row0130Part14.lo⟩,
  ⟨highNodesPart15, Row0130Part15.lo⟩,
  ⟨highNodesPart16, Row0130Part16.lo⟩,
  ⟨highNodesPart17, Row0130Part17.lo⟩,
  ⟨highNodesPart18, Row0130Part18.lo⟩,
  ⟨highNodesPart19, Row0130Part19.lo⟩,
  ⟨highNodesPart20, Row0130Part20.lo⟩,
  ⟨highNodesPart21, Row0130Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd13a4dfcc381755366b7e657e3b524f8a5276cfda1da3d5572826d51894f948862d44dd93a2da1d10cc030c0d5b2fb6a801d7441bcf4202c61fd81847b3b483d6e28542789cbe6c7030664cc88617f92f09fa14310ee125284625fbfec85c70aacc859fb5079d4d7f30b65a66ecb31cf2acefdf68d6cefa452207dbc97be9c9ab48211b945458a53148e241a77b4c944e840ad0b244558194a29bb6c4b619f5d655c9ac6e94921432b333970dd2417c16c53ce971b6765e492d1f3312037f8688063be45f4f90736fbed70de72ec9440bd56bc02fd589c38d793eb41a5d33f1b543ee32c76993128fedf090a8353107c4c13829dc6a8e8e675c5ea44430180c9d51f592dcbffaf907e22e05d6b1ea8546ad44a54a8995dbc0b66ab826ea223a7631977f2df8a7dde92bf9aac6189ffd123026c92e8f2efb208f2658d532e613b3d37927b376b69d9889fe3f3500a3c2f1271163c3bdf564f50af546e61cedaabbe4dc6eb151c3b42dafe5a996be1940594037d4814823e42056c4127b393fca61eff7bc0fd3eeadbe2f98d8cb19d8dd722eda3e70c80001a661842d4943f7014fdf110b290309ce0ce49d2d7541b78edd7 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0130Part00.lo_sum,
    Row0130Part01.lo_sum,
    Row0130Part02.lo_sum,
    Row0130Part03.lo_sum,
    Row0130Part04.lo_sum,
    Row0130Part05.lo_sum,
    Row0130Part06.lo_sum,
    Row0130Part07.lo_sum,
    Row0130Part08.lo_sum,
    Row0130Part09.lo_sum,
    Row0130Part10.lo_sum,
    Row0130Part11.lo_sum,
    Row0130Part12.lo_sum,
    Row0130Part13.lo_sum,
    Row0130Part14.lo_sum,
    Row0130Part15.lo_sum,
    Row0130Part16.lo_sum,
    Row0130Part17.lo_sum,
    Row0130Part18.lo_sum,
    Row0130Part19.lo_sum,
    Row0130Part20.lo_sum,
    Row0130Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0130Part00.hi⟩,
  ⟨highNodesPart01, Row0130Part01.hi⟩,
  ⟨highNodesPart02, Row0130Part02.hi⟩,
  ⟨highNodesPart03, Row0130Part03.hi⟩,
  ⟨highNodesPart04, Row0130Part04.hi⟩,
  ⟨highNodesPart05, Row0130Part05.hi⟩,
  ⟨highNodesPart06, Row0130Part06.hi⟩,
  ⟨highNodesPart07, Row0130Part07.hi⟩,
  ⟨highNodesPart08, Row0130Part08.hi⟩,
  ⟨highNodesPart09, Row0130Part09.hi⟩,
  ⟨highNodesPart10, Row0130Part10.hi⟩,
  ⟨highNodesPart11, Row0130Part11.hi⟩,
  ⟨highNodesPart12, Row0130Part12.hi⟩,
  ⟨highNodesPart13, Row0130Part13.hi⟩,
  ⟨highNodesPart14, Row0130Part14.hi⟩,
  ⟨highNodesPart15, Row0130Part15.hi⟩,
  ⟨highNodesPart16, Row0130Part16.hi⟩,
  ⟨highNodesPart17, Row0130Part17.hi⟩,
  ⟨highNodesPart18, Row0130Part18.hi⟩,
  ⟨highNodesPart19, Row0130Part19.hi⟩,
  ⟨highNodesPart20, Row0130Part20.hi⟩,
  ⟨highNodesPart21, Row0130Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd13a4dfcc381755366b7e657e3b524f8a5276cfda1da3d5572826d51894f948862d44dd93a2da1d10cc030c0d5b2fb6a801d7441bcf4202c61fd81847b3b483d6e28542789cbe6c7030664cc88617f92f09fa14310ee125284625fbfec85c70aacc859fb5079d4d7f30b65a66ecb31cf2acefdf68d6cefa452207dbc97be9c9ab48211b945458a53148e241a77b4c944e840ad0b244558194a29bb6c4b619f5d655c9ac6e94921432b333970dd2417c16c53ce971b6765e492d1f3312037f8688063be45f4f90736fbed70de72ec9440bd56bc02fd589c38d793eb41a5d33f1b543ee32c76993128fedf090a8353107c4c13829dc6a8e8e675c5ea44430180c9d51f592dcbffaf907e22e05d6b1ea8546ad44a54a8995dbc0b66ab826ea223a7631977f2df8a7dde92bf9aac6189ffd123026c92e8f2efb208f2658d532e613b3d37927b376b69d9889fe3f3500a3c2f1271163c3bdf564f50af546e61cedaabbe4dc6eb151c3b42dafe5a996be1940594037d4814823e42056c4127b393fca61eff7bc0fd3eeadbe2f98d8cb19d8dd722eda3e70c80001a661842d4943f7014fdf110b290309ce0ce49d2d7541b78eddc (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0130Part00.hi_sum,
    Row0130Part01.hi_sum,
    Row0130Part02.hi_sum,
    Row0130Part03.hi_sum,
    Row0130Part04.hi_sum,
    Row0130Part05.hi_sum,
    Row0130Part06.hi_sum,
    Row0130Part07.hi_sum,
    Row0130Part08.hi_sum,
    Row0130Part09.hi_sum,
    Row0130Part10.hi_sum,
    Row0130Part11.hi_sum,
    Row0130Part12.hi_sum,
    Row0130Part13.hi_sum,
    Row0130Part14.hi_sum,
    Row0130Part15.hi_sum,
    Row0130Part16.hi_sum,
    Row0130Part17.hi_sum,
    Row0130Part18.hi_sum,
    Row0130Part19.hi_sum,
    Row0130Part20.hi_sum,
    Row0130Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (129 : Fin 1000) = true := by
  have hlo : (rowAt (129 : Fin 1000).val).lo = 0xd13a4dfcc381755366b7e657e3b524f8a5276cfda1da3d5572826d51894f948862d44dd93a2da1d10cc030c0d5b2fb6a801d7441bcf4202c61fd81847b3b483d6e28542789cbe6c7030664cc88617f92f09fa14310ee125284625fbfec85c70aacc859fb5079d4d7f30b65a66ecb31cf2acefdf68d6cefa452207dbc97be9c9ab48211b945458a53148e241a77b4c944e840ad0b244558194a29bb6c4b619f5d655c9ac6e94921432b333970dd2417c16c53ce971b6765e492d1f3312037f8688063be45f4f90736fbed70de72ec9440bd56bc02fd589c38d793eb41a5d33f1b543ee32c76993128fedf090a8353107c4c13829dc6a8e8e675c5ea44430180c9d51f592dcbffaf907e22e05d6b1ea8546ad44a54a8995dbc0b66ab826ea223a7631977f2df8a7dde92bf9aac6189ffd123026c92e8f2efb208f2658d532e613b3d37927b376b69d9889fe3f3500a3c2f1271163c3bdf564f50af546e61cedaabbe4dc6eb151c3b42dafe5a996be1940594037d4814823e42056c4127b393fca61eff7bc0fd3eeadbe2f98d8cb19d8dd722eda3e70c80001a661842d4943f7014fdf110b290309ce0ce49d2d7541b78edd7 := by decide +kernel
  have hden : bracketDen (focusAt (129 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd13a4dfcc381755366b7e657e3b524f8a5276cfda1da3d5572826d51894f948862d44dd93a2da1d10cc030c0d5b2fb6a801d7441bcf4202c61fd81847b3b483d6e28542789cbe6c7030664cc88617f92f09fa14310ee125284625fbfec85c70aacc859fb5079d4d7f30b65a66ecb31cf2acefdf68d6cefa452207dbc97be9c9ab48211b945458a53148e241a77b4c944e840ad0b244558194a29bb6c4b619f5d655c9ac6e94921432b333970dd2417c16c53ce971b6765e492d1f3312037f8688063be45f4f90736fbed70de72ec9440bd56bc02fd589c38d793eb41a5d33f1b543ee32c76993128fedf090a8353107c4c13829dc6a8e8e675c5ea44430180c9d51f592dcbffaf907e22e05d6b1ea8546ad44a54a8995dbc0b66ab826ea223a7631977f2df8a7dde92bf9aac6189ffd123026c92e8f2efb208f2658d532e613b3d37927b376b69d9889fe3f3500a3c2f1271163c3bdf564f50af546e61cedaabbe4dc6eb151c3b42dafe5a996be1940594037d4814823e42056c4127b393fca61eff7bc0fd3eeadbe2f98d8cb19d8dd722eda3e70c80001a661842d4943f7014fdf110b290309ce0ce49d2d7541b78edd7 : ℤ) + 5 = 0xd13a4dfcc381755366b7e657e3b524f8a5276cfda1da3d5572826d51894f948862d44dd93a2da1d10cc030c0d5b2fb6a801d7441bcf4202c61fd81847b3b483d6e28542789cbe6c7030664cc88617f92f09fa14310ee125284625fbfec85c70aacc859fb5079d4d7f30b65a66ecb31cf2acefdf68d6cefa452207dbc97be9c9ab48211b945458a53148e241a77b4c944e840ad0b244558194a29bb6c4b619f5d655c9ac6e94921432b333970dd2417c16c53ce971b6765e492d1f3312037f8688063be45f4f90736fbed70de72ec9440bd56bc02fd589c38d793eb41a5d33f1b543ee32c76993128fedf090a8353107c4c13829dc6a8e8e675c5ea44430180c9d51f592dcbffaf907e22e05d6b1ea8546ad44a54a8995dbc0b66ab826ea223a7631977f2df8a7dde92bf9aac6189ffd123026c92e8f2efb208f2658d532e613b3d37927b376b69d9889fe3f3500a3c2f1271163c3bdf564f50af546e61cedaabbe4dc6eb151c3b42dafe5a996be1940594037d4814823e42056c4127b393fca61eff7bc0fd3eeadbe2f98d8cb19d8dd722eda3e70c80001a661842d4943f7014fdf110b290309ce0ce49d2d7541b78eddc by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0130 :
    betaHardy (catalogLo (129 : Fin 1000)) * betaHardy (catalogHi (129 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
