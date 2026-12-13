import Fujii.HardyHigh.Row0104Part00
import Fujii.HardyHigh.Row0104Part01
import Fujii.HardyHigh.Row0104Part02
import Fujii.HardyHigh.Row0104Part03
import Fujii.HardyHigh.Row0104Part04
import Fujii.HardyHigh.Row0104Part05
import Fujii.HardyHigh.Row0104Part06
import Fujii.HardyHigh.Row0104Part07
import Fujii.HardyHigh.Row0104Part08
import Fujii.HardyHigh.Row0104Part09
import Fujii.HardyHigh.Row0104Part10
import Fujii.HardyHigh.Row0104Part11
import Fujii.HardyHigh.Row0104Part12
import Fujii.HardyHigh.Row0104Part13
import Fujii.HardyHigh.Row0104Part14
import Fujii.HardyHigh.Row0104Part15
import Fujii.HardyHigh.Row0104Part16
import Fujii.HardyHigh.Row0104Part17
import Fujii.HardyHigh.Row0104Part18
import Fujii.HardyHigh.Row0104Part19
import Fujii.HardyHigh.Row0104Part20
import Fujii.HardyHigh.Row0104Part21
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
  ⟨highNodesPart00, Row0104Part00.lo⟩,
  ⟨highNodesPart01, Row0104Part01.lo⟩,
  ⟨highNodesPart02, Row0104Part02.lo⟩,
  ⟨highNodesPart03, Row0104Part03.lo⟩,
  ⟨highNodesPart04, Row0104Part04.lo⟩,
  ⟨highNodesPart05, Row0104Part05.lo⟩,
  ⟨highNodesPart06, Row0104Part06.lo⟩,
  ⟨highNodesPart07, Row0104Part07.lo⟩,
  ⟨highNodesPart08, Row0104Part08.lo⟩,
  ⟨highNodesPart09, Row0104Part09.lo⟩,
  ⟨highNodesPart10, Row0104Part10.lo⟩,
  ⟨highNodesPart11, Row0104Part11.lo⟩,
  ⟨highNodesPart12, Row0104Part12.lo⟩,
  ⟨highNodesPart13, Row0104Part13.lo⟩,
  ⟨highNodesPart14, Row0104Part14.lo⟩,
  ⟨highNodesPart15, Row0104Part15.lo⟩,
  ⟨highNodesPart16, Row0104Part16.lo⟩,
  ⟨highNodesPart17, Row0104Part17.lo⟩,
  ⟨highNodesPart18, Row0104Part18.lo⟩,
  ⟨highNodesPart19, Row0104Part19.lo⟩,
  ⟨highNodesPart20, Row0104Part20.lo⟩,
  ⟨highNodesPart21, Row0104Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xaeea433677c13530147b29018d1201008326671af2509adbd319aae24342a9655917f18d4fb4bad2b362d7519969a2dfb8859a8b11490385af66de7173f3607e24bef8a78d7dbb9108e3508dea5050d7c77961d3e86727d4d9d2750a7c391449d56a488551fc3eb7f81433f7e58e6ad88f209d39b6bc349b8d80e519af900ddf2832ceb7473a5694cded0b2cc19160547a44bcc59aa78ca98ce0cd5129e195de3af632683666dbe896eb870d08d688cc4a17c893a7a2b4e3db3b407952c53ed296a33c8d8ae599fb78c7fb0921f2624b3112a3667e7f91bd882cda065d5d58ea106b9977a9cb2d4a6ccccffcd3d4e5482cefb6ad4d9ec0430f83d366bbfbdebea3ab34c868742caa3df82cd5c0a0acb4c8f9a2e8cd53c6e16c7e71669adaa08532071e32b7304cd81039f9d460af2405dffefff93d0f19406374cddf163bdfa0d6b37c3a73da3c0bfa0906899380470b8e487e341dbe150c355e3a560c2491cc448e738be3d92cba3afa5d7906914d7120a5ab545c219986790b20ab5f45007e1287492dea9020beee4129d763abe134d020ab98368a10440fb8d0d445ec1d6919b22c9022de76db4c59008e8dd2b871c6 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0104Part00.lo_sum,
    Row0104Part01.lo_sum,
    Row0104Part02.lo_sum,
    Row0104Part03.lo_sum,
    Row0104Part04.lo_sum,
    Row0104Part05.lo_sum,
    Row0104Part06.lo_sum,
    Row0104Part07.lo_sum,
    Row0104Part08.lo_sum,
    Row0104Part09.lo_sum,
    Row0104Part10.lo_sum,
    Row0104Part11.lo_sum,
    Row0104Part12.lo_sum,
    Row0104Part13.lo_sum,
    Row0104Part14.lo_sum,
    Row0104Part15.lo_sum,
    Row0104Part16.lo_sum,
    Row0104Part17.lo_sum,
    Row0104Part18.lo_sum,
    Row0104Part19.lo_sum,
    Row0104Part20.lo_sum,
    Row0104Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0104Part00.hi⟩,
  ⟨highNodesPart01, Row0104Part01.hi⟩,
  ⟨highNodesPart02, Row0104Part02.hi⟩,
  ⟨highNodesPart03, Row0104Part03.hi⟩,
  ⟨highNodesPart04, Row0104Part04.hi⟩,
  ⟨highNodesPart05, Row0104Part05.hi⟩,
  ⟨highNodesPart06, Row0104Part06.hi⟩,
  ⟨highNodesPart07, Row0104Part07.hi⟩,
  ⟨highNodesPart08, Row0104Part08.hi⟩,
  ⟨highNodesPart09, Row0104Part09.hi⟩,
  ⟨highNodesPart10, Row0104Part10.hi⟩,
  ⟨highNodesPart11, Row0104Part11.hi⟩,
  ⟨highNodesPart12, Row0104Part12.hi⟩,
  ⟨highNodesPart13, Row0104Part13.hi⟩,
  ⟨highNodesPart14, Row0104Part14.hi⟩,
  ⟨highNodesPart15, Row0104Part15.hi⟩,
  ⟨highNodesPart16, Row0104Part16.hi⟩,
  ⟨highNodesPart17, Row0104Part17.hi⟩,
  ⟨highNodesPart18, Row0104Part18.hi⟩,
  ⟨highNodesPart19, Row0104Part19.hi⟩,
  ⟨highNodesPart20, Row0104Part20.hi⟩,
  ⟨highNodesPart21, Row0104Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xaeea433677c13530147b29018d1201008326671af2509adbd319aae24342a9655917f18d4fb4bad2b362d7519969a2dfb8859a8b11490385af66de7173f3607e24bef8a78d7dbb9108e3508dea5050d7c77961d3e86727d4d9d2750a7c391449d56a488551fc3eb7f81433f7e58e6ad88f209d39b6bc349b8d80e519af900ddf2832ceb7473a5694cded0b2cc19160547a44bcc59aa78ca98ce0cd5129e195de3af632683666dbe896eb870d08d688cc4a17c893a7a2b4e3db3b407952c53ed296a33c8d8ae599fb78c7fb0921f2624b3112a3667e7f91bd882cda065d5d58ea106b9977a9cb2d4a6ccccffcd3d4e5482cefb6ad4d9ec0430f83d366bbfbdebea3ab34c868742caa3df82cd5c0a0acb4c8f9a2e8cd53c6e16c7e71669adaa08532071e32b7304cd81039f9d460af2405dffefff93d0f19406374cddf163bdfa0d6b37c3a73da3c0bfa0906899380470b8e487e341dbe150c355e3a560c2491cc448e738be3d92cba3afa5d7906914d7120a5ab545c219986790b20ab5f45007e1287492dea9020beee4129d763abe134d020ab98368a10440fb8d0d445ec1d6919b22c9022de76db4c59008e8dd2b871cb (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0104Part00.hi_sum,
    Row0104Part01.hi_sum,
    Row0104Part02.hi_sum,
    Row0104Part03.hi_sum,
    Row0104Part04.hi_sum,
    Row0104Part05.hi_sum,
    Row0104Part06.hi_sum,
    Row0104Part07.hi_sum,
    Row0104Part08.hi_sum,
    Row0104Part09.hi_sum,
    Row0104Part10.hi_sum,
    Row0104Part11.hi_sum,
    Row0104Part12.hi_sum,
    Row0104Part13.hi_sum,
    Row0104Part14.hi_sum,
    Row0104Part15.hi_sum,
    Row0104Part16.hi_sum,
    Row0104Part17.hi_sum,
    Row0104Part18.hi_sum,
    Row0104Part19.hi_sum,
    Row0104Part20.hi_sum,
    Row0104Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (103 : Fin 1000) = true := by
  have hlo : (rowAt (103 : Fin 1000).val).lo = 0xaeea433677c13530147b29018d1201008326671af2509adbd319aae24342a9655917f18d4fb4bad2b362d7519969a2dfb8859a8b11490385af66de7173f3607e24bef8a78d7dbb9108e3508dea5050d7c77961d3e86727d4d9d2750a7c391449d56a488551fc3eb7f81433f7e58e6ad88f209d39b6bc349b8d80e519af900ddf2832ceb7473a5694cded0b2cc19160547a44bcc59aa78ca98ce0cd5129e195de3af632683666dbe896eb870d08d688cc4a17c893a7a2b4e3db3b407952c53ed296a33c8d8ae599fb78c7fb0921f2624b3112a3667e7f91bd882cda065d5d58ea106b9977a9cb2d4a6ccccffcd3d4e5482cefb6ad4d9ec0430f83d366bbfbdebea3ab34c868742caa3df82cd5c0a0acb4c8f9a2e8cd53c6e16c7e71669adaa08532071e32b7304cd81039f9d460af2405dffefff93d0f19406374cddf163bdfa0d6b37c3a73da3c0bfa0906899380470b8e487e341dbe150c355e3a560c2491cc448e738be3d92cba3afa5d7906914d7120a5ab545c219986790b20ab5f45007e1287492dea9020beee4129d763abe134d020ab98368a10440fb8d0d445ec1d6919b22c9022de76db4c59008e8dd2b871c6 := by decide +kernel
  have hden : bracketDen (focusAt (103 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xaeea433677c13530147b29018d1201008326671af2509adbd319aae24342a9655917f18d4fb4bad2b362d7519969a2dfb8859a8b11490385af66de7173f3607e24bef8a78d7dbb9108e3508dea5050d7c77961d3e86727d4d9d2750a7c391449d56a488551fc3eb7f81433f7e58e6ad88f209d39b6bc349b8d80e519af900ddf2832ceb7473a5694cded0b2cc19160547a44bcc59aa78ca98ce0cd5129e195de3af632683666dbe896eb870d08d688cc4a17c893a7a2b4e3db3b407952c53ed296a33c8d8ae599fb78c7fb0921f2624b3112a3667e7f91bd882cda065d5d58ea106b9977a9cb2d4a6ccccffcd3d4e5482cefb6ad4d9ec0430f83d366bbfbdebea3ab34c868742caa3df82cd5c0a0acb4c8f9a2e8cd53c6e16c7e71669adaa08532071e32b7304cd81039f9d460af2405dffefff93d0f19406374cddf163bdfa0d6b37c3a73da3c0bfa0906899380470b8e487e341dbe150c355e3a560c2491cc448e738be3d92cba3afa5d7906914d7120a5ab545c219986790b20ab5f45007e1287492dea9020beee4129d763abe134d020ab98368a10440fb8d0d445ec1d6919b22c9022de76db4c59008e8dd2b871c6 : ℤ) + 5 = 0xaeea433677c13530147b29018d1201008326671af2509adbd319aae24342a9655917f18d4fb4bad2b362d7519969a2dfb8859a8b11490385af66de7173f3607e24bef8a78d7dbb9108e3508dea5050d7c77961d3e86727d4d9d2750a7c391449d56a488551fc3eb7f81433f7e58e6ad88f209d39b6bc349b8d80e519af900ddf2832ceb7473a5694cded0b2cc19160547a44bcc59aa78ca98ce0cd5129e195de3af632683666dbe896eb870d08d688cc4a17c893a7a2b4e3db3b407952c53ed296a33c8d8ae599fb78c7fb0921f2624b3112a3667e7f91bd882cda065d5d58ea106b9977a9cb2d4a6ccccffcd3d4e5482cefb6ad4d9ec0430f83d366bbfbdebea3ab34c868742caa3df82cd5c0a0acb4c8f9a2e8cd53c6e16c7e71669adaa08532071e32b7304cd81039f9d460af2405dffefff93d0f19406374cddf163bdfa0d6b37c3a73da3c0bfa0906899380470b8e487e341dbe150c355e3a560c2491cc448e738be3d92cba3afa5d7906914d7120a5ab545c219986790b20ab5f45007e1287492dea9020beee4129d763abe134d020ab98368a10440fb8d0d445ec1d6919b22c9022de76db4c59008e8dd2b871cb by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0104 :
    betaHardy (catalogLo (103 : Fin 1000)) * betaHardy (catalogHi (103 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
