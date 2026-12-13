import Fujii.HardyHigh.Row0011Part00
import Fujii.HardyHigh.Row0011Part01
import Fujii.HardyHigh.Row0011Part02
import Fujii.HardyHigh.Row0011Part03
import Fujii.HardyHigh.Row0011Part04
import Fujii.HardyHigh.Row0011Part05
import Fujii.HardyHigh.Row0011Part06
import Fujii.HardyHigh.Row0011Part07
import Fujii.HardyHigh.Row0011Part08
import Fujii.HardyHigh.Row0011Part09
import Fujii.HardyHigh.Row0011Part10
import Fujii.HardyHigh.Row0011Part11
import Fujii.HardyHigh.Row0011Part12
import Fujii.HardyHigh.Row0011Part13
import Fujii.HardyHigh.Row0011Part14
import Fujii.HardyHigh.Row0011Part15
import Fujii.HardyHigh.Row0011Part16
import Fujii.HardyHigh.Row0011Part17
import Fujii.HardyHigh.Row0011Part18
import Fujii.HardyHigh.Row0011Part19
import Fujii.HardyHigh.Row0011Part20
import Fujii.HardyHigh.Row0011Part21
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
  ⟨highNodesPart00, Row0011Part00.lo⟩,
  ⟨highNodesPart01, Row0011Part01.lo⟩,
  ⟨highNodesPart02, Row0011Part02.lo⟩,
  ⟨highNodesPart03, Row0011Part03.lo⟩,
  ⟨highNodesPart04, Row0011Part04.lo⟩,
  ⟨highNodesPart05, Row0011Part05.lo⟩,
  ⟨highNodesPart06, Row0011Part06.lo⟩,
  ⟨highNodesPart07, Row0011Part07.lo⟩,
  ⟨highNodesPart08, Row0011Part08.lo⟩,
  ⟨highNodesPart09, Row0011Part09.lo⟩,
  ⟨highNodesPart10, Row0011Part10.lo⟩,
  ⟨highNodesPart11, Row0011Part11.lo⟩,
  ⟨highNodesPart12, Row0011Part12.lo⟩,
  ⟨highNodesPart13, Row0011Part13.lo⟩,
  ⟨highNodesPart14, Row0011Part14.lo⟩,
  ⟨highNodesPart15, Row0011Part15.lo⟩,
  ⟨highNodesPart16, Row0011Part16.lo⟩,
  ⟨highNodesPart17, Row0011Part17.lo⟩,
  ⟨highNodesPart18, Row0011Part18.lo⟩,
  ⟨highNodesPart19, Row0011Part19.lo⟩,
  ⟨highNodesPart20, Row0011Part20.lo⟩,
  ⟨highNodesPart21, Row0011Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x209799894719997f8d46b02cf00ac20c29f90e5628d9dd4b1b25e3ab61986e7517a5917a738626cb3a1240e4e1758bb4a16c8d8bbe6669bf5918d3d001611b608b6086c69f2558e6aee2636b00a50fbf1d319d2c7a35c773e98ffaea06b555bcfc471ada851a062b6de51e3f92616e7559563335bdfcee5d061a5f4ad7a5732b644494ea4f2cb3c5122f6d8f28dfa1cf7d0540aa7c94eea0477b53e2a222754e4fb6513d4369668be75a7898cfd1be9fd2dfa1ef0dc9a3b19256cb0919e0e8299fdc7f9fb76e7b7fd226657eda89796ce581b9e5212656eb13fb6dc6a257ecfc5ab8aacce15527cd125b6446ff70652424226979af9d1213eb0eec5e3125463eaf9818fcbce0b2ae75b2544a223cbfdf929eae62f3e8d2c30262447a916711c126c5ae5f560b935c762bbe2321745fe0dd70857fa37b3192882d2af6c9e14a02f3357e23cdc49e667f80d81f9f2771e4b8a1ca19cc16462544d8a6cb6c06fa7194a3dd060e9a34efa682edda77d23172b38f6fc003327b70ba00f6adc969aab3735ca8b0a894798d9d8a3ee3509965609c17d5db3093ee03a049e1385ff7341d8c236b0df847dd6794a119b0e0bff2efc9 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0011Part00.lo_sum,
    Row0011Part01.lo_sum,
    Row0011Part02.lo_sum,
    Row0011Part03.lo_sum,
    Row0011Part04.lo_sum,
    Row0011Part05.lo_sum,
    Row0011Part06.lo_sum,
    Row0011Part07.lo_sum,
    Row0011Part08.lo_sum,
    Row0011Part09.lo_sum,
    Row0011Part10.lo_sum,
    Row0011Part11.lo_sum,
    Row0011Part12.lo_sum,
    Row0011Part13.lo_sum,
    Row0011Part14.lo_sum,
    Row0011Part15.lo_sum,
    Row0011Part16.lo_sum,
    Row0011Part17.lo_sum,
    Row0011Part18.lo_sum,
    Row0011Part19.lo_sum,
    Row0011Part20.lo_sum,
    Row0011Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0011Part00.hi⟩,
  ⟨highNodesPart01, Row0011Part01.hi⟩,
  ⟨highNodesPart02, Row0011Part02.hi⟩,
  ⟨highNodesPart03, Row0011Part03.hi⟩,
  ⟨highNodesPart04, Row0011Part04.hi⟩,
  ⟨highNodesPart05, Row0011Part05.hi⟩,
  ⟨highNodesPart06, Row0011Part06.hi⟩,
  ⟨highNodesPart07, Row0011Part07.hi⟩,
  ⟨highNodesPart08, Row0011Part08.hi⟩,
  ⟨highNodesPart09, Row0011Part09.hi⟩,
  ⟨highNodesPart10, Row0011Part10.hi⟩,
  ⟨highNodesPart11, Row0011Part11.hi⟩,
  ⟨highNodesPart12, Row0011Part12.hi⟩,
  ⟨highNodesPart13, Row0011Part13.hi⟩,
  ⟨highNodesPart14, Row0011Part14.hi⟩,
  ⟨highNodesPart15, Row0011Part15.hi⟩,
  ⟨highNodesPart16, Row0011Part16.hi⟩,
  ⟨highNodesPart17, Row0011Part17.hi⟩,
  ⟨highNodesPart18, Row0011Part18.hi⟩,
  ⟨highNodesPart19, Row0011Part19.hi⟩,
  ⟨highNodesPart20, Row0011Part20.hi⟩,
  ⟨highNodesPart21, Row0011Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x209799894719997f8d46b02cf00ac20c29f90e5628d9dd4b1b25e3ab61986e7517a5917a738626cb3a1240e4e1758bb4a16c8d8bbe6669bf5918d3d001611b608b6086c69f2558e6aee2636b00a50fbf1d319d2c7a35c773e98ffaea06b555bcfc471ada851a062b6de51e3f92616e7559563335bdfcee5d061a5f4ad7a5732b644494ea4f2cb3c5122f6d8f28dfa1cf7d0540aa7c94eea0477b53e2a222754e4fb6513d4369668be75a7898cfd1be9fd2dfa1ef0dc9a3b19256cb0919e0e8299fdc7f9fb76e7b7fd226657eda89796ce581b9e5212656eb13fb6dc6a257ecfc5ab8aacce15527cd125b6446ff70652424226979af9d1213eb0eec5e3125463eaf9818fcbce0b2ae75b2544a223cbfdf929eae62f3e8d2c30262447a916711c126c5ae5f560b935c762bbe2321745fe0dd70857fa37b3192882d2af6c9e14a02f3357e23cdc49e667f80d81f9f2771e4b8a1ca19cc16462544d8a6cb6c06fa7194a3dd060e9a34efa682edda77d23172b38f6fc003327b70ba00f6adc969aab3735ca8b0a894798d9d8a3ee3509965609c17d5db3093ee03a049e1385ff7341d8c236b0df847dd6794a119b0e0bff2efce (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0011Part00.hi_sum,
    Row0011Part01.hi_sum,
    Row0011Part02.hi_sum,
    Row0011Part03.hi_sum,
    Row0011Part04.hi_sum,
    Row0011Part05.hi_sum,
    Row0011Part06.hi_sum,
    Row0011Part07.hi_sum,
    Row0011Part08.hi_sum,
    Row0011Part09.hi_sum,
    Row0011Part10.hi_sum,
    Row0011Part11.hi_sum,
    Row0011Part12.hi_sum,
    Row0011Part13.hi_sum,
    Row0011Part14.hi_sum,
    Row0011Part15.hi_sum,
    Row0011Part16.hi_sum,
    Row0011Part17.hi_sum,
    Row0011Part18.hi_sum,
    Row0011Part19.hi_sum,
    Row0011Part20.hi_sum,
    Row0011Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (10 : Fin 1000) = true := by
  have hlo : (rowAt (10 : Fin 1000).val).lo = 0x209799894719997f8d46b02cf00ac20c29f90e5628d9dd4b1b25e3ab61986e7517a5917a738626cb3a1240e4e1758bb4a16c8d8bbe6669bf5918d3d001611b608b6086c69f2558e6aee2636b00a50fbf1d319d2c7a35c773e98ffaea06b555bcfc471ada851a062b6de51e3f92616e7559563335bdfcee5d061a5f4ad7a5732b644494ea4f2cb3c5122f6d8f28dfa1cf7d0540aa7c94eea0477b53e2a222754e4fb6513d4369668be75a7898cfd1be9fd2dfa1ef0dc9a3b19256cb0919e0e8299fdc7f9fb76e7b7fd226657eda89796ce581b9e5212656eb13fb6dc6a257ecfc5ab8aacce15527cd125b6446ff70652424226979af9d1213eb0eec5e3125463eaf9818fcbce0b2ae75b2544a223cbfdf929eae62f3e8d2c30262447a916711c126c5ae5f560b935c762bbe2321745fe0dd70857fa37b3192882d2af6c9e14a02f3357e23cdc49e667f80d81f9f2771e4b8a1ca19cc16462544d8a6cb6c06fa7194a3dd060e9a34efa682edda77d23172b38f6fc003327b70ba00f6adc969aab3735ca8b0a894798d9d8a3ee3509965609c17d5db3093ee03a049e1385ff7341d8c236b0df847dd6794a119b0e0bff2efc9 := by decide +kernel
  have hden : bracketDen (focusAt (10 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x209799894719997f8d46b02cf00ac20c29f90e5628d9dd4b1b25e3ab61986e7517a5917a738626cb3a1240e4e1758bb4a16c8d8bbe6669bf5918d3d001611b608b6086c69f2558e6aee2636b00a50fbf1d319d2c7a35c773e98ffaea06b555bcfc471ada851a062b6de51e3f92616e7559563335bdfcee5d061a5f4ad7a5732b644494ea4f2cb3c5122f6d8f28dfa1cf7d0540aa7c94eea0477b53e2a222754e4fb6513d4369668be75a7898cfd1be9fd2dfa1ef0dc9a3b19256cb0919e0e8299fdc7f9fb76e7b7fd226657eda89796ce581b9e5212656eb13fb6dc6a257ecfc5ab8aacce15527cd125b6446ff70652424226979af9d1213eb0eec5e3125463eaf9818fcbce0b2ae75b2544a223cbfdf929eae62f3e8d2c30262447a916711c126c5ae5f560b935c762bbe2321745fe0dd70857fa37b3192882d2af6c9e14a02f3357e23cdc49e667f80d81f9f2771e4b8a1ca19cc16462544d8a6cb6c06fa7194a3dd060e9a34efa682edda77d23172b38f6fc003327b70ba00f6adc969aab3735ca8b0a894798d9d8a3ee3509965609c17d5db3093ee03a049e1385ff7341d8c236b0df847dd6794a119b0e0bff2efc9 : ℤ) + 5 = 0x209799894719997f8d46b02cf00ac20c29f90e5628d9dd4b1b25e3ab61986e7517a5917a738626cb3a1240e4e1758bb4a16c8d8bbe6669bf5918d3d001611b608b6086c69f2558e6aee2636b00a50fbf1d319d2c7a35c773e98ffaea06b555bcfc471ada851a062b6de51e3f92616e7559563335bdfcee5d061a5f4ad7a5732b644494ea4f2cb3c5122f6d8f28dfa1cf7d0540aa7c94eea0477b53e2a222754e4fb6513d4369668be75a7898cfd1be9fd2dfa1ef0dc9a3b19256cb0919e0e8299fdc7f9fb76e7b7fd226657eda89796ce581b9e5212656eb13fb6dc6a257ecfc5ab8aacce15527cd125b6446ff70652424226979af9d1213eb0eec5e3125463eaf9818fcbce0b2ae75b2544a223cbfdf929eae62f3e8d2c30262447a916711c126c5ae5f560b935c762bbe2321745fe0dd70857fa37b3192882d2af6c9e14a02f3357e23cdc49e667f80d81f9f2771e4b8a1ca19cc16462544d8a6cb6c06fa7194a3dd060e9a34efa682edda77d23172b38f6fc003327b70ba00f6adc969aab3735ca8b0a894798d9d8a3ee3509965609c17d5db3093ee03a049e1385ff7341d8c236b0df847dd6794a119b0e0bff2efce by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0011 :
    betaHardy (catalogLo (10 : Fin 1000)) * betaHardy (catalogHi (10 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
