import Fujii.HardyHigh.Row0154Part00
import Fujii.HardyHigh.Row0154Part01
import Fujii.HardyHigh.Row0154Part02
import Fujii.HardyHigh.Row0154Part03
import Fujii.HardyHigh.Row0154Part04
import Fujii.HardyHigh.Row0154Part05
import Fujii.HardyHigh.Row0154Part06
import Fujii.HardyHigh.Row0154Part07
import Fujii.HardyHigh.Row0154Part08
import Fujii.HardyHigh.Row0154Part09
import Fujii.HardyHigh.Row0154Part10
import Fujii.HardyHigh.Row0154Part11
import Fujii.HardyHigh.Row0154Part12
import Fujii.HardyHigh.Row0154Part13
import Fujii.HardyHigh.Row0154Part14
import Fujii.HardyHigh.Row0154Part15
import Fujii.HardyHigh.Row0154Part16
import Fujii.HardyHigh.Row0154Part17
import Fujii.HardyHigh.Row0154Part18
import Fujii.HardyHigh.Row0154Part19
import Fujii.HardyHigh.Row0154Part20
import Fujii.HardyHigh.Row0154Part21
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
  ⟨highNodesPart00, Row0154Part00.lo⟩,
  ⟨highNodesPart01, Row0154Part01.lo⟩,
  ⟨highNodesPart02, Row0154Part02.lo⟩,
  ⟨highNodesPart03, Row0154Part03.lo⟩,
  ⟨highNodesPart04, Row0154Part04.lo⟩,
  ⟨highNodesPart05, Row0154Part05.lo⟩,
  ⟨highNodesPart06, Row0154Part06.lo⟩,
  ⟨highNodesPart07, Row0154Part07.lo⟩,
  ⟨highNodesPart08, Row0154Part08.lo⟩,
  ⟨highNodesPart09, Row0154Part09.lo⟩,
  ⟨highNodesPart10, Row0154Part10.lo⟩,
  ⟨highNodesPart11, Row0154Part11.lo⟩,
  ⟨highNodesPart12, Row0154Part12.lo⟩,
  ⟨highNodesPart13, Row0154Part13.lo⟩,
  ⟨highNodesPart14, Row0154Part14.lo⟩,
  ⟨highNodesPart15, Row0154Part15.lo⟩,
  ⟨highNodesPart16, Row0154Part16.lo⟩,
  ⟨highNodesPart17, Row0154Part17.lo⟩,
  ⟨highNodesPart18, Row0154Part18.lo⟩,
  ⟨highNodesPart19, Row0154Part19.lo⟩,
  ⟨highNodesPart20, Row0154Part20.lo⟩,
  ⟨highNodesPart21, Row0154Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xef56a72890920c1f10825c3639144c8cd80a59e56fd00b45a46d3c8a0d0e71289840926f395d3d379d397c5a34c13edfd7e1d78e6023f6d90986632e19e97359cd699a7a45a11d3795c3e7f383f54403beabe7fc52f58441c02326b6384855e9f9e91da757f98afb49abad61132f86fc48ad22d7c5ef9e689b6f6c9ad8d9ded77a3dce2b16f3a4ea11369eb95ed9abbf74d55d29b549c4b653d9395bf4e26f65e0756eb184d1aa41d7f748b74dda3f78e4c0f89a13b5711b934c53480b0ea15aec7e263cb7687052f11c570229c3fbe0accb5f5441b0cf5e47a89dd7358382f917c63f9451678de21ec28d800ce3c82657a254214a85062a16ddc6f5a3456f1d2bca6174cec7690afef8b70bc0dbdefce9cc2d9836d14544cb0790d145f67d7f8a7fd2306bd78070ca7bc439a59243f416f312457b4908e89546e804f12c775029f888fb8e413e6bde35f837cc673a540218b169990489c327eb3514aa91b8579626f3296b0f1f2d0184263e98b81231646d4b07d2286b6dfda1b18ad8b0c4182b3b89979146a4e5586ec62e451f13121c4feb137ac8f0dc4e02baee105d14b041ddbaeebc28bc191435617d61b5dc7884 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0154Part00.lo_sum,
    Row0154Part01.lo_sum,
    Row0154Part02.lo_sum,
    Row0154Part03.lo_sum,
    Row0154Part04.lo_sum,
    Row0154Part05.lo_sum,
    Row0154Part06.lo_sum,
    Row0154Part07.lo_sum,
    Row0154Part08.lo_sum,
    Row0154Part09.lo_sum,
    Row0154Part10.lo_sum,
    Row0154Part11.lo_sum,
    Row0154Part12.lo_sum,
    Row0154Part13.lo_sum,
    Row0154Part14.lo_sum,
    Row0154Part15.lo_sum,
    Row0154Part16.lo_sum,
    Row0154Part17.lo_sum,
    Row0154Part18.lo_sum,
    Row0154Part19.lo_sum,
    Row0154Part20.lo_sum,
    Row0154Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0154Part00.hi⟩,
  ⟨highNodesPart01, Row0154Part01.hi⟩,
  ⟨highNodesPart02, Row0154Part02.hi⟩,
  ⟨highNodesPart03, Row0154Part03.hi⟩,
  ⟨highNodesPart04, Row0154Part04.hi⟩,
  ⟨highNodesPart05, Row0154Part05.hi⟩,
  ⟨highNodesPart06, Row0154Part06.hi⟩,
  ⟨highNodesPart07, Row0154Part07.hi⟩,
  ⟨highNodesPart08, Row0154Part08.hi⟩,
  ⟨highNodesPart09, Row0154Part09.hi⟩,
  ⟨highNodesPart10, Row0154Part10.hi⟩,
  ⟨highNodesPart11, Row0154Part11.hi⟩,
  ⟨highNodesPart12, Row0154Part12.hi⟩,
  ⟨highNodesPart13, Row0154Part13.hi⟩,
  ⟨highNodesPart14, Row0154Part14.hi⟩,
  ⟨highNodesPart15, Row0154Part15.hi⟩,
  ⟨highNodesPart16, Row0154Part16.hi⟩,
  ⟨highNodesPart17, Row0154Part17.hi⟩,
  ⟨highNodesPart18, Row0154Part18.hi⟩,
  ⟨highNodesPart19, Row0154Part19.hi⟩,
  ⟨highNodesPart20, Row0154Part20.hi⟩,
  ⟨highNodesPart21, Row0154Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xef56a72890920c1f10825c3639144c8cd80a59e56fd00b45a46d3c8a0d0e71289840926f395d3d379d397c5a34c13edfd7e1d78e6023f6d90986632e19e97359cd699a7a45a11d3795c3e7f383f54403beabe7fc52f58441c02326b6384855e9f9e91da757f98afb49abad61132f86fc48ad22d7c5ef9e689b6f6c9ad8d9ded77a3dce2b16f3a4ea11369eb95ed9abbf74d55d29b549c4b653d9395bf4e26f65e0756eb184d1aa41d7f748b74dda3f78e4c0f89a13b5711b934c53480b0ea15aec7e263cb7687052f11c570229c3fbe0accb5f5441b0cf5e47a89dd7358382f917c63f9451678de21ec28d800ce3c82657a254214a85062a16ddc6f5a3456f1d2bca6174cec7690afef8b70bc0dbdefce9cc2d9836d14544cb0790d145f67d7f8a7fd2306bd78070ca7bc439a59243f416f312457b4908e89546e804f12c775029f888fb8e413e6bde35f837cc673a540218b169990489c327eb3514aa91b8579626f3296b0f1f2d0184263e98b81231646d4b07d2286b6dfda1b18ad8b0c4182b3b89979146a4e5586ec62e451f13121c4feb137ac8f0dc4e02baee105d14b041ddbaeebc28bc191435617d61b5dc7889 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0154Part00.hi_sum,
    Row0154Part01.hi_sum,
    Row0154Part02.hi_sum,
    Row0154Part03.hi_sum,
    Row0154Part04.hi_sum,
    Row0154Part05.hi_sum,
    Row0154Part06.hi_sum,
    Row0154Part07.hi_sum,
    Row0154Part08.hi_sum,
    Row0154Part09.hi_sum,
    Row0154Part10.hi_sum,
    Row0154Part11.hi_sum,
    Row0154Part12.hi_sum,
    Row0154Part13.hi_sum,
    Row0154Part14.hi_sum,
    Row0154Part15.hi_sum,
    Row0154Part16.hi_sum,
    Row0154Part17.hi_sum,
    Row0154Part18.hi_sum,
    Row0154Part19.hi_sum,
    Row0154Part20.hi_sum,
    Row0154Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (153 : Fin 1000) = true := by
  have hlo : (rowAt (153 : Fin 1000).val).lo = 0xef56a72890920c1f10825c3639144c8cd80a59e56fd00b45a46d3c8a0d0e71289840926f395d3d379d397c5a34c13edfd7e1d78e6023f6d90986632e19e97359cd699a7a45a11d3795c3e7f383f54403beabe7fc52f58441c02326b6384855e9f9e91da757f98afb49abad61132f86fc48ad22d7c5ef9e689b6f6c9ad8d9ded77a3dce2b16f3a4ea11369eb95ed9abbf74d55d29b549c4b653d9395bf4e26f65e0756eb184d1aa41d7f748b74dda3f78e4c0f89a13b5711b934c53480b0ea15aec7e263cb7687052f11c570229c3fbe0accb5f5441b0cf5e47a89dd7358382f917c63f9451678de21ec28d800ce3c82657a254214a85062a16ddc6f5a3456f1d2bca6174cec7690afef8b70bc0dbdefce9cc2d9836d14544cb0790d145f67d7f8a7fd2306bd78070ca7bc439a59243f416f312457b4908e89546e804f12c775029f888fb8e413e6bde35f837cc673a540218b169990489c327eb3514aa91b8579626f3296b0f1f2d0184263e98b81231646d4b07d2286b6dfda1b18ad8b0c4182b3b89979146a4e5586ec62e451f13121c4feb137ac8f0dc4e02baee105d14b041ddbaeebc28bc191435617d61b5dc7884 := by decide +kernel
  have hden : bracketDen (focusAt (153 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xef56a72890920c1f10825c3639144c8cd80a59e56fd00b45a46d3c8a0d0e71289840926f395d3d379d397c5a34c13edfd7e1d78e6023f6d90986632e19e97359cd699a7a45a11d3795c3e7f383f54403beabe7fc52f58441c02326b6384855e9f9e91da757f98afb49abad61132f86fc48ad22d7c5ef9e689b6f6c9ad8d9ded77a3dce2b16f3a4ea11369eb95ed9abbf74d55d29b549c4b653d9395bf4e26f65e0756eb184d1aa41d7f748b74dda3f78e4c0f89a13b5711b934c53480b0ea15aec7e263cb7687052f11c570229c3fbe0accb5f5441b0cf5e47a89dd7358382f917c63f9451678de21ec28d800ce3c82657a254214a85062a16ddc6f5a3456f1d2bca6174cec7690afef8b70bc0dbdefce9cc2d9836d14544cb0790d145f67d7f8a7fd2306bd78070ca7bc439a59243f416f312457b4908e89546e804f12c775029f888fb8e413e6bde35f837cc673a540218b169990489c327eb3514aa91b8579626f3296b0f1f2d0184263e98b81231646d4b07d2286b6dfda1b18ad8b0c4182b3b89979146a4e5586ec62e451f13121c4feb137ac8f0dc4e02baee105d14b041ddbaeebc28bc191435617d61b5dc7884 : ℤ) + 5 = 0xef56a72890920c1f10825c3639144c8cd80a59e56fd00b45a46d3c8a0d0e71289840926f395d3d379d397c5a34c13edfd7e1d78e6023f6d90986632e19e97359cd699a7a45a11d3795c3e7f383f54403beabe7fc52f58441c02326b6384855e9f9e91da757f98afb49abad61132f86fc48ad22d7c5ef9e689b6f6c9ad8d9ded77a3dce2b16f3a4ea11369eb95ed9abbf74d55d29b549c4b653d9395bf4e26f65e0756eb184d1aa41d7f748b74dda3f78e4c0f89a13b5711b934c53480b0ea15aec7e263cb7687052f11c570229c3fbe0accb5f5441b0cf5e47a89dd7358382f917c63f9451678de21ec28d800ce3c82657a254214a85062a16ddc6f5a3456f1d2bca6174cec7690afef8b70bc0dbdefce9cc2d9836d14544cb0790d145f67d7f8a7fd2306bd78070ca7bc439a59243f416f312457b4908e89546e804f12c775029f888fb8e413e6bde35f837cc673a540218b169990489c327eb3514aa91b8579626f3296b0f1f2d0184263e98b81231646d4b07d2286b6dfda1b18ad8b0c4182b3b89979146a4e5586ec62e451f13121c4feb137ac8f0dc4e02baee105d14b041ddbaeebc28bc191435617d61b5dc7889 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0154 :
    betaHardy (catalogLo (153 : Fin 1000)) * betaHardy (catalogHi (153 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
