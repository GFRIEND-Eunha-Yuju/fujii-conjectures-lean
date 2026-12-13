import Fujii.HardyHigh.Row0121Part00
import Fujii.HardyHigh.Row0121Part01
import Fujii.HardyHigh.Row0121Part02
import Fujii.HardyHigh.Row0121Part03
import Fujii.HardyHigh.Row0121Part04
import Fujii.HardyHigh.Row0121Part05
import Fujii.HardyHigh.Row0121Part06
import Fujii.HardyHigh.Row0121Part07
import Fujii.HardyHigh.Row0121Part08
import Fujii.HardyHigh.Row0121Part09
import Fujii.HardyHigh.Row0121Part10
import Fujii.HardyHigh.Row0121Part11
import Fujii.HardyHigh.Row0121Part12
import Fujii.HardyHigh.Row0121Part13
import Fujii.HardyHigh.Row0121Part14
import Fujii.HardyHigh.Row0121Part15
import Fujii.HardyHigh.Row0121Part16
import Fujii.HardyHigh.Row0121Part17
import Fujii.HardyHigh.Row0121Part18
import Fujii.HardyHigh.Row0121Part19
import Fujii.HardyHigh.Row0121Part20
import Fujii.HardyHigh.Row0121Part21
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
  ⟨highNodesPart00, Row0121Part00.lo⟩,
  ⟨highNodesPart01, Row0121Part01.lo⟩,
  ⟨highNodesPart02, Row0121Part02.lo⟩,
  ⟨highNodesPart03, Row0121Part03.lo⟩,
  ⟨highNodesPart04, Row0121Part04.lo⟩,
  ⟨highNodesPart05, Row0121Part05.lo⟩,
  ⟨highNodesPart06, Row0121Part06.lo⟩,
  ⟨highNodesPart07, Row0121Part07.lo⟩,
  ⟨highNodesPart08, Row0121Part08.lo⟩,
  ⟨highNodesPart09, Row0121Part09.lo⟩,
  ⟨highNodesPart10, Row0121Part10.lo⟩,
  ⟨highNodesPart11, Row0121Part11.lo⟩,
  ⟨highNodesPart12, Row0121Part12.lo⟩,
  ⟨highNodesPart13, Row0121Part13.lo⟩,
  ⟨highNodesPart14, Row0121Part14.lo⟩,
  ⟨highNodesPart15, Row0121Part15.lo⟩,
  ⟨highNodesPart16, Row0121Part16.lo⟩,
  ⟨highNodesPart17, Row0121Part17.lo⟩,
  ⟨highNodesPart18, Row0121Part18.lo⟩,
  ⟨highNodesPart19, Row0121Part19.lo⟩,
  ⟨highNodesPart20, Row0121Part20.lo⟩,
  ⟨highNodesPart21, Row0121Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc51d0acfc38683836c763e6991539e5ed119c3798cacedde2d16eb95bf7270e07c8deb8e33023af4630927c9eb8f7c55e9dbf2f1af89808cdec82c6b932580a87d942a381e08842c8a1800e8f235a7abc7f8aa2c969726c344f2388aede965a9f12a856218834a78bafcff158e517dfc334c6e71c50714d24d760670d687eaa767d1a656d506b80112d792c5ec46528c77a7c874e3904f9b4d9f52ebcdaa5483f71e20242ebd8222943559a784e862c36ffef5a80de94d5678d2f8664e9b1afa528044d2076cb9bbea0a5a5ec7cd4d36e63dd083c38f5bb39153946a7a47a732e4a53d5334ff978ac2651698783897a204cd19e9130ad4a21739b57298ef588e55057a770b342172d4537e5dc19512ba3fda1cc1f32ee37cddb7040678dd53263aadc5ccaf26d72f4ff17eda97a55bd2d82e2de28afe0c413ecb4d903b5a4c03e72500cbdc94e29c5681a07ec166f694d71b63589bf14523519a9ca312b1dbb9f427f88e6e752a24465d4c0446a6340a6c1b72298ba16b2432de8a02b2630ccb903ff1b57e08af209a590a352898743ce4f333a409579c32b7fd39893c10ef28abe387d6e698a7520b363facca7b273f84 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0121Part00.lo_sum,
    Row0121Part01.lo_sum,
    Row0121Part02.lo_sum,
    Row0121Part03.lo_sum,
    Row0121Part04.lo_sum,
    Row0121Part05.lo_sum,
    Row0121Part06.lo_sum,
    Row0121Part07.lo_sum,
    Row0121Part08.lo_sum,
    Row0121Part09.lo_sum,
    Row0121Part10.lo_sum,
    Row0121Part11.lo_sum,
    Row0121Part12.lo_sum,
    Row0121Part13.lo_sum,
    Row0121Part14.lo_sum,
    Row0121Part15.lo_sum,
    Row0121Part16.lo_sum,
    Row0121Part17.lo_sum,
    Row0121Part18.lo_sum,
    Row0121Part19.lo_sum,
    Row0121Part20.lo_sum,
    Row0121Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0121Part00.hi⟩,
  ⟨highNodesPart01, Row0121Part01.hi⟩,
  ⟨highNodesPart02, Row0121Part02.hi⟩,
  ⟨highNodesPart03, Row0121Part03.hi⟩,
  ⟨highNodesPart04, Row0121Part04.hi⟩,
  ⟨highNodesPart05, Row0121Part05.hi⟩,
  ⟨highNodesPart06, Row0121Part06.hi⟩,
  ⟨highNodesPart07, Row0121Part07.hi⟩,
  ⟨highNodesPart08, Row0121Part08.hi⟩,
  ⟨highNodesPart09, Row0121Part09.hi⟩,
  ⟨highNodesPart10, Row0121Part10.hi⟩,
  ⟨highNodesPart11, Row0121Part11.hi⟩,
  ⟨highNodesPart12, Row0121Part12.hi⟩,
  ⟨highNodesPart13, Row0121Part13.hi⟩,
  ⟨highNodesPart14, Row0121Part14.hi⟩,
  ⟨highNodesPart15, Row0121Part15.hi⟩,
  ⟨highNodesPart16, Row0121Part16.hi⟩,
  ⟨highNodesPart17, Row0121Part17.hi⟩,
  ⟨highNodesPart18, Row0121Part18.hi⟩,
  ⟨highNodesPart19, Row0121Part19.hi⟩,
  ⟨highNodesPart20, Row0121Part20.hi⟩,
  ⟨highNodesPart21, Row0121Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc51d0acfc38683836c763e6991539e5ed119c3798cacedde2d16eb95bf7270e07c8deb8e33023af4630927c9eb8f7c55e9dbf2f1af89808cdec82c6b932580a87d942a381e08842c8a1800e8f235a7abc7f8aa2c969726c344f2388aede965a9f12a856218834a78bafcff158e517dfc334c6e71c50714d24d760670d687eaa767d1a656d506b80112d792c5ec46528c77a7c874e3904f9b4d9f52ebcdaa5483f71e20242ebd8222943559a784e862c36ffef5a80de94d5678d2f8664e9b1afa528044d2076cb9bbea0a5a5ec7cd4d36e63dd083c38f5bb39153946a7a47a732e4a53d5334ff978ac2651698783897a204cd19e9130ad4a21739b57298ef588e55057a770b342172d4537e5dc19512ba3fda1cc1f32ee37cddb7040678dd53263aadc5ccaf26d72f4ff17eda97a55bd2d82e2de28afe0c413ecb4d903b5a4c03e72500cbdc94e29c5681a07ec166f694d71b63589bf14523519a9ca312b1dbb9f427f88e6e752a24465d4c0446a6340a6c1b72298ba16b2432de8a02b2630ccb903ff1b57e08af209a590a352898743ce4f333a409579c32b7fd39893c10ef28abe387d6e698a7520b363facca7b273f89 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0121Part00.hi_sum,
    Row0121Part01.hi_sum,
    Row0121Part02.hi_sum,
    Row0121Part03.hi_sum,
    Row0121Part04.hi_sum,
    Row0121Part05.hi_sum,
    Row0121Part06.hi_sum,
    Row0121Part07.hi_sum,
    Row0121Part08.hi_sum,
    Row0121Part09.hi_sum,
    Row0121Part10.hi_sum,
    Row0121Part11.hi_sum,
    Row0121Part12.hi_sum,
    Row0121Part13.hi_sum,
    Row0121Part14.hi_sum,
    Row0121Part15.hi_sum,
    Row0121Part16.hi_sum,
    Row0121Part17.hi_sum,
    Row0121Part18.hi_sum,
    Row0121Part19.hi_sum,
    Row0121Part20.hi_sum,
    Row0121Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (120 : Fin 1000) = true := by
  have hlo : (rowAt (120 : Fin 1000).val).lo = 0xc51d0acfc38683836c763e6991539e5ed119c3798cacedde2d16eb95bf7270e07c8deb8e33023af4630927c9eb8f7c55e9dbf2f1af89808cdec82c6b932580a87d942a381e08842c8a1800e8f235a7abc7f8aa2c969726c344f2388aede965a9f12a856218834a78bafcff158e517dfc334c6e71c50714d24d760670d687eaa767d1a656d506b80112d792c5ec46528c77a7c874e3904f9b4d9f52ebcdaa5483f71e20242ebd8222943559a784e862c36ffef5a80de94d5678d2f8664e9b1afa528044d2076cb9bbea0a5a5ec7cd4d36e63dd083c38f5bb39153946a7a47a732e4a53d5334ff978ac2651698783897a204cd19e9130ad4a21739b57298ef588e55057a770b342172d4537e5dc19512ba3fda1cc1f32ee37cddb7040678dd53263aadc5ccaf26d72f4ff17eda97a55bd2d82e2de28afe0c413ecb4d903b5a4c03e72500cbdc94e29c5681a07ec166f694d71b63589bf14523519a9ca312b1dbb9f427f88e6e752a24465d4c0446a6340a6c1b72298ba16b2432de8a02b2630ccb903ff1b57e08af209a590a352898743ce4f333a409579c32b7fd39893c10ef28abe387d6e698a7520b363facca7b273f84 := by decide +kernel
  have hden : bracketDen (focusAt (120 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc51d0acfc38683836c763e6991539e5ed119c3798cacedde2d16eb95bf7270e07c8deb8e33023af4630927c9eb8f7c55e9dbf2f1af89808cdec82c6b932580a87d942a381e08842c8a1800e8f235a7abc7f8aa2c969726c344f2388aede965a9f12a856218834a78bafcff158e517dfc334c6e71c50714d24d760670d687eaa767d1a656d506b80112d792c5ec46528c77a7c874e3904f9b4d9f52ebcdaa5483f71e20242ebd8222943559a784e862c36ffef5a80de94d5678d2f8664e9b1afa528044d2076cb9bbea0a5a5ec7cd4d36e63dd083c38f5bb39153946a7a47a732e4a53d5334ff978ac2651698783897a204cd19e9130ad4a21739b57298ef588e55057a770b342172d4537e5dc19512ba3fda1cc1f32ee37cddb7040678dd53263aadc5ccaf26d72f4ff17eda97a55bd2d82e2de28afe0c413ecb4d903b5a4c03e72500cbdc94e29c5681a07ec166f694d71b63589bf14523519a9ca312b1dbb9f427f88e6e752a24465d4c0446a6340a6c1b72298ba16b2432de8a02b2630ccb903ff1b57e08af209a590a352898743ce4f333a409579c32b7fd39893c10ef28abe387d6e698a7520b363facca7b273f84 : ℤ) + 5 = 0xc51d0acfc38683836c763e6991539e5ed119c3798cacedde2d16eb95bf7270e07c8deb8e33023af4630927c9eb8f7c55e9dbf2f1af89808cdec82c6b932580a87d942a381e08842c8a1800e8f235a7abc7f8aa2c969726c344f2388aede965a9f12a856218834a78bafcff158e517dfc334c6e71c50714d24d760670d687eaa767d1a656d506b80112d792c5ec46528c77a7c874e3904f9b4d9f52ebcdaa5483f71e20242ebd8222943559a784e862c36ffef5a80de94d5678d2f8664e9b1afa528044d2076cb9bbea0a5a5ec7cd4d36e63dd083c38f5bb39153946a7a47a732e4a53d5334ff978ac2651698783897a204cd19e9130ad4a21739b57298ef588e55057a770b342172d4537e5dc19512ba3fda1cc1f32ee37cddb7040678dd53263aadc5ccaf26d72f4ff17eda97a55bd2d82e2de28afe0c413ecb4d903b5a4c03e72500cbdc94e29c5681a07ec166f694d71b63589bf14523519a9ca312b1dbb9f427f88e6e752a24465d4c0446a6340a6c1b72298ba16b2432de8a02b2630ccb903ff1b57e08af209a590a352898743ce4f333a409579c32b7fd39893c10ef28abe387d6e698a7520b363facca7b273f89 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0121 :
    betaHardy (catalogLo (120 : Fin 1000)) * betaHardy (catalogHi (120 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
