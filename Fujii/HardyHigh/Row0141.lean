import Fujii.HardyHigh.Row0141Part00
import Fujii.HardyHigh.Row0141Part01
import Fujii.HardyHigh.Row0141Part02
import Fujii.HardyHigh.Row0141Part03
import Fujii.HardyHigh.Row0141Part04
import Fujii.HardyHigh.Row0141Part05
import Fujii.HardyHigh.Row0141Part06
import Fujii.HardyHigh.Row0141Part07
import Fujii.HardyHigh.Row0141Part08
import Fujii.HardyHigh.Row0141Part09
import Fujii.HardyHigh.Row0141Part10
import Fujii.HardyHigh.Row0141Part11
import Fujii.HardyHigh.Row0141Part12
import Fujii.HardyHigh.Row0141Part13
import Fujii.HardyHigh.Row0141Part14
import Fujii.HardyHigh.Row0141Part15
import Fujii.HardyHigh.Row0141Part16
import Fujii.HardyHigh.Row0141Part17
import Fujii.HardyHigh.Row0141Part18
import Fujii.HardyHigh.Row0141Part19
import Fujii.HardyHigh.Row0141Part20
import Fujii.HardyHigh.Row0141Part21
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
  ⟨highNodesPart00, Row0141Part00.lo⟩,
  ⟨highNodesPart01, Row0141Part01.lo⟩,
  ⟨highNodesPart02, Row0141Part02.lo⟩,
  ⟨highNodesPart03, Row0141Part03.lo⟩,
  ⟨highNodesPart04, Row0141Part04.lo⟩,
  ⟨highNodesPart05, Row0141Part05.lo⟩,
  ⟨highNodesPart06, Row0141Part06.lo⟩,
  ⟨highNodesPart07, Row0141Part07.lo⟩,
  ⟨highNodesPart08, Row0141Part08.lo⟩,
  ⟨highNodesPart09, Row0141Part09.lo⟩,
  ⟨highNodesPart10, Row0141Part10.lo⟩,
  ⟨highNodesPart11, Row0141Part11.lo⟩,
  ⟨highNodesPart12, Row0141Part12.lo⟩,
  ⟨highNodesPart13, Row0141Part13.lo⟩,
  ⟨highNodesPart14, Row0141Part14.lo⟩,
  ⟨highNodesPart15, Row0141Part15.lo⟩,
  ⟨highNodesPart16, Row0141Part16.lo⟩,
  ⟨highNodesPart17, Row0141Part17.lo⟩,
  ⟨highNodesPart18, Row0141Part18.lo⟩,
  ⟨highNodesPart19, Row0141Part19.lo⟩,
  ⟨highNodesPart20, Row0141Part20.lo⟩,
  ⟨highNodesPart21, Row0141Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xdf00cb5ebb50da26bc58ac4c073494eb6a890895725bd45fb9e8bdac50f0c787dcdff52a6e9cf9fdbbbce463321a43cdabc063ddab18b5c719a3ccfe85a148323bb6bfb34e39931f2017ac0f627f63e02655d0eb08bc1fc07d2db73a042a0476c00e0093188617cb1b381e77ac6ab978562a5bb1c2bb181fbbe603fc4b05d63a5ebcd25c480111087cc22eb8a4642c7dd8a3360ae4d7c2fbcae4e135604af12da4de1692160216fff85b51a5c9d78e3162dc78750ab7c9a9556c18480e7c8b3828070296534c82e869ee1a23c099bee7ffd197d59e80691202e0bf88d1792653e9b9046664652c56c4a4a445776d765ae61b420098e026a691484d5c263faa0679efefc4465ba66c60ce36e9f74bfa03a1a827f34f8168a8c00df90c48ccfd0ec2dbf8e76275df69315a356e082bca038c732f333640b372211582dcb8b4f39dc5ad0f502de3cd6c29888cab1eb4bc51265c292208b09962802a592c4784b496d18ca0a869e30a31285dba592da2a8964ba7afcb113bf7cf91c7273d298548cc785bfa6d7b318b8b54c1ff9902de17916f4fdf3c01887fd9b13e3e755b8161411629861701c418d619b930454f162ce8d2 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0141Part00.lo_sum,
    Row0141Part01.lo_sum,
    Row0141Part02.lo_sum,
    Row0141Part03.lo_sum,
    Row0141Part04.lo_sum,
    Row0141Part05.lo_sum,
    Row0141Part06.lo_sum,
    Row0141Part07.lo_sum,
    Row0141Part08.lo_sum,
    Row0141Part09.lo_sum,
    Row0141Part10.lo_sum,
    Row0141Part11.lo_sum,
    Row0141Part12.lo_sum,
    Row0141Part13.lo_sum,
    Row0141Part14.lo_sum,
    Row0141Part15.lo_sum,
    Row0141Part16.lo_sum,
    Row0141Part17.lo_sum,
    Row0141Part18.lo_sum,
    Row0141Part19.lo_sum,
    Row0141Part20.lo_sum,
    Row0141Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0141Part00.hi⟩,
  ⟨highNodesPart01, Row0141Part01.hi⟩,
  ⟨highNodesPart02, Row0141Part02.hi⟩,
  ⟨highNodesPart03, Row0141Part03.hi⟩,
  ⟨highNodesPart04, Row0141Part04.hi⟩,
  ⟨highNodesPart05, Row0141Part05.hi⟩,
  ⟨highNodesPart06, Row0141Part06.hi⟩,
  ⟨highNodesPart07, Row0141Part07.hi⟩,
  ⟨highNodesPart08, Row0141Part08.hi⟩,
  ⟨highNodesPart09, Row0141Part09.hi⟩,
  ⟨highNodesPart10, Row0141Part10.hi⟩,
  ⟨highNodesPart11, Row0141Part11.hi⟩,
  ⟨highNodesPart12, Row0141Part12.hi⟩,
  ⟨highNodesPart13, Row0141Part13.hi⟩,
  ⟨highNodesPart14, Row0141Part14.hi⟩,
  ⟨highNodesPart15, Row0141Part15.hi⟩,
  ⟨highNodesPart16, Row0141Part16.hi⟩,
  ⟨highNodesPart17, Row0141Part17.hi⟩,
  ⟨highNodesPart18, Row0141Part18.hi⟩,
  ⟨highNodesPart19, Row0141Part19.hi⟩,
  ⟨highNodesPart20, Row0141Part20.hi⟩,
  ⟨highNodesPart21, Row0141Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xdf00cb5ebb50da26bc58ac4c073494eb6a890895725bd45fb9e8bdac50f0c787dcdff52a6e9cf9fdbbbce463321a43cdabc063ddab18b5c719a3ccfe85a148323bb6bfb34e39931f2017ac0f627f63e02655d0eb08bc1fc07d2db73a042a0476c00e0093188617cb1b381e77ac6ab978562a5bb1c2bb181fbbe603fc4b05d63a5ebcd25c480111087cc22eb8a4642c7dd8a3360ae4d7c2fbcae4e135604af12da4de1692160216fff85b51a5c9d78e3162dc78750ab7c9a9556c18480e7c8b3828070296534c82e869ee1a23c099bee7ffd197d59e80691202e0bf88d1792653e9b9046664652c56c4a4a445776d765ae61b420098e026a691484d5c263faa0679efefc4465ba66c60ce36e9f74bfa03a1a827f34f8168a8c00df90c48ccfd0ec2dbf8e76275df69315a356e082bca038c732f333640b372211582dcb8b4f39dc5ad0f502de3cd6c29888cab1eb4bc51265c292208b09962802a592c4784b496d18ca0a869e30a31285dba592da2a8964ba7afcb113bf7cf91c7273d298548cc785bfa6d7b318b8b54c1ff9902de17916f4fdf3c01887fd9b13e3e755b8161411629861701c418d619b930454f162ce8d7 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0141Part00.hi_sum,
    Row0141Part01.hi_sum,
    Row0141Part02.hi_sum,
    Row0141Part03.hi_sum,
    Row0141Part04.hi_sum,
    Row0141Part05.hi_sum,
    Row0141Part06.hi_sum,
    Row0141Part07.hi_sum,
    Row0141Part08.hi_sum,
    Row0141Part09.hi_sum,
    Row0141Part10.hi_sum,
    Row0141Part11.hi_sum,
    Row0141Part12.hi_sum,
    Row0141Part13.hi_sum,
    Row0141Part14.hi_sum,
    Row0141Part15.hi_sum,
    Row0141Part16.hi_sum,
    Row0141Part17.hi_sum,
    Row0141Part18.hi_sum,
    Row0141Part19.hi_sum,
    Row0141Part20.hi_sum,
    Row0141Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (140 : Fin 1000) = true := by
  have hlo : (rowAt (140 : Fin 1000).val).lo = 0xdf00cb5ebb50da26bc58ac4c073494eb6a890895725bd45fb9e8bdac50f0c787dcdff52a6e9cf9fdbbbce463321a43cdabc063ddab18b5c719a3ccfe85a148323bb6bfb34e39931f2017ac0f627f63e02655d0eb08bc1fc07d2db73a042a0476c00e0093188617cb1b381e77ac6ab978562a5bb1c2bb181fbbe603fc4b05d63a5ebcd25c480111087cc22eb8a4642c7dd8a3360ae4d7c2fbcae4e135604af12da4de1692160216fff85b51a5c9d78e3162dc78750ab7c9a9556c18480e7c8b3828070296534c82e869ee1a23c099bee7ffd197d59e80691202e0bf88d1792653e9b9046664652c56c4a4a445776d765ae61b420098e026a691484d5c263faa0679efefc4465ba66c60ce36e9f74bfa03a1a827f34f8168a8c00df90c48ccfd0ec2dbf8e76275df69315a356e082bca038c732f333640b372211582dcb8b4f39dc5ad0f502de3cd6c29888cab1eb4bc51265c292208b09962802a592c4784b496d18ca0a869e30a31285dba592da2a8964ba7afcb113bf7cf91c7273d298548cc785bfa6d7b318b8b54c1ff9902de17916f4fdf3c01887fd9b13e3e755b8161411629861701c418d619b930454f162ce8d2 := by decide +kernel
  have hden : bracketDen (focusAt (140 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xdf00cb5ebb50da26bc58ac4c073494eb6a890895725bd45fb9e8bdac50f0c787dcdff52a6e9cf9fdbbbce463321a43cdabc063ddab18b5c719a3ccfe85a148323bb6bfb34e39931f2017ac0f627f63e02655d0eb08bc1fc07d2db73a042a0476c00e0093188617cb1b381e77ac6ab978562a5bb1c2bb181fbbe603fc4b05d63a5ebcd25c480111087cc22eb8a4642c7dd8a3360ae4d7c2fbcae4e135604af12da4de1692160216fff85b51a5c9d78e3162dc78750ab7c9a9556c18480e7c8b3828070296534c82e869ee1a23c099bee7ffd197d59e80691202e0bf88d1792653e9b9046664652c56c4a4a445776d765ae61b420098e026a691484d5c263faa0679efefc4465ba66c60ce36e9f74bfa03a1a827f34f8168a8c00df90c48ccfd0ec2dbf8e76275df69315a356e082bca038c732f333640b372211582dcb8b4f39dc5ad0f502de3cd6c29888cab1eb4bc51265c292208b09962802a592c4784b496d18ca0a869e30a31285dba592da2a8964ba7afcb113bf7cf91c7273d298548cc785bfa6d7b318b8b54c1ff9902de17916f4fdf3c01887fd9b13e3e755b8161411629861701c418d619b930454f162ce8d2 : ℤ) + 5 = 0xdf00cb5ebb50da26bc58ac4c073494eb6a890895725bd45fb9e8bdac50f0c787dcdff52a6e9cf9fdbbbce463321a43cdabc063ddab18b5c719a3ccfe85a148323bb6bfb34e39931f2017ac0f627f63e02655d0eb08bc1fc07d2db73a042a0476c00e0093188617cb1b381e77ac6ab978562a5bb1c2bb181fbbe603fc4b05d63a5ebcd25c480111087cc22eb8a4642c7dd8a3360ae4d7c2fbcae4e135604af12da4de1692160216fff85b51a5c9d78e3162dc78750ab7c9a9556c18480e7c8b3828070296534c82e869ee1a23c099bee7ffd197d59e80691202e0bf88d1792653e9b9046664652c56c4a4a445776d765ae61b420098e026a691484d5c263faa0679efefc4465ba66c60ce36e9f74bfa03a1a827f34f8168a8c00df90c48ccfd0ec2dbf8e76275df69315a356e082bca038c732f333640b372211582dcb8b4f39dc5ad0f502de3cd6c29888cab1eb4bc51265c292208b09962802a592c4784b496d18ca0a869e30a31285dba592da2a8964ba7afcb113bf7cf91c7273d298548cc785bfa6d7b318b8b54c1ff9902de17916f4fdf3c01887fd9b13e3e755b8161411629861701c418d619b930454f162ce8d7 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0141 :
    betaHardy (catalogLo (140 : Fin 1000)) * betaHardy (catalogHi (140 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
