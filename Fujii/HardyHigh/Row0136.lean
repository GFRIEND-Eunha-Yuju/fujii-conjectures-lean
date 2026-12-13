import Fujii.HardyHigh.Row0136Part00
import Fujii.HardyHigh.Row0136Part01
import Fujii.HardyHigh.Row0136Part02
import Fujii.HardyHigh.Row0136Part03
import Fujii.HardyHigh.Row0136Part04
import Fujii.HardyHigh.Row0136Part05
import Fujii.HardyHigh.Row0136Part06
import Fujii.HardyHigh.Row0136Part07
import Fujii.HardyHigh.Row0136Part08
import Fujii.HardyHigh.Row0136Part09
import Fujii.HardyHigh.Row0136Part10
import Fujii.HardyHigh.Row0136Part11
import Fujii.HardyHigh.Row0136Part12
import Fujii.HardyHigh.Row0136Part13
import Fujii.HardyHigh.Row0136Part14
import Fujii.HardyHigh.Row0136Part15
import Fujii.HardyHigh.Row0136Part16
import Fujii.HardyHigh.Row0136Part17
import Fujii.HardyHigh.Row0136Part18
import Fujii.HardyHigh.Row0136Part19
import Fujii.HardyHigh.Row0136Part20
import Fujii.HardyHigh.Row0136Part21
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
  ⟨highNodesPart00, Row0136Part00.lo⟩,
  ⟨highNodesPart01, Row0136Part01.lo⟩,
  ⟨highNodesPart02, Row0136Part02.lo⟩,
  ⟨highNodesPart03, Row0136Part03.lo⟩,
  ⟨highNodesPart04, Row0136Part04.lo⟩,
  ⟨highNodesPart05, Row0136Part05.lo⟩,
  ⟨highNodesPart06, Row0136Part06.lo⟩,
  ⟨highNodesPart07, Row0136Part07.lo⟩,
  ⟨highNodesPart08, Row0136Part08.lo⟩,
  ⟨highNodesPart09, Row0136Part09.lo⟩,
  ⟨highNodesPart10, Row0136Part10.lo⟩,
  ⟨highNodesPart11, Row0136Part11.lo⟩,
  ⟨highNodesPart12, Row0136Part12.lo⟩,
  ⟨highNodesPart13, Row0136Part13.lo⟩,
  ⟨highNodesPart14, Row0136Part14.lo⟩,
  ⟨highNodesPart15, Row0136Part15.lo⟩,
  ⟨highNodesPart16, Row0136Part16.lo⟩,
  ⟨highNodesPart17, Row0136Part17.lo⟩,
  ⟨highNodesPart18, Row0136Part18.lo⟩,
  ⟨highNodesPart19, Row0136Part19.lo⟩,
  ⟨highNodesPart20, Row0136Part20.lo⟩,
  ⟨highNodesPart21, Row0136Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd8b41305dbd94f99169e924141e091caf618532a1424a9419e0808ad12ed2b225ae24817f624d600e17e828be6e8f3e73506e1f1b4f6f65082c991e5447ddb4c746775f1918da392ed4d7770b4983e12fec756d41c11ba6a3e780f94ce5fea0013ce1fea3ffe7d74b2b2595588d25c163ec5d3b842405f5b0784ebfd36b583903377db1c02d13305c28af78ec83739a1f97dcbca98e7b83c4b606a39fbbab5a26d61e24596e18fd0378243be399e857c9b67d7f1ce96e407eb36082ad4b33dccbddc1bfee4493548b3d5fc24bdf540d94e8974c7b3e7c4354c13160540da6023481846b60671665bae8da8399cbe249379dbfc692c5f853756fe32b99fd459715f3b7dd7eea6b72be88967a3fb709c9ef1f97c50e81aad2dce5d2da3ee6e2924adce7f90ed0cea615697b0621cb153d5cd508570b01ebff7ae398719c25db5e20592768859e3c12c639f671b6ef59c57a66d583cd0708303d478c0909336836301c38913e4c0153a13af18dfb486f892f5e6afa239e923eef4c37a9847486a583e9c3714ba4374201a91212fc94cd662a27847ae58cae6d8557a35996483b6b9b5696cacb61c3133f6d44ba3d6ae40fe86 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0136Part00.lo_sum,
    Row0136Part01.lo_sum,
    Row0136Part02.lo_sum,
    Row0136Part03.lo_sum,
    Row0136Part04.lo_sum,
    Row0136Part05.lo_sum,
    Row0136Part06.lo_sum,
    Row0136Part07.lo_sum,
    Row0136Part08.lo_sum,
    Row0136Part09.lo_sum,
    Row0136Part10.lo_sum,
    Row0136Part11.lo_sum,
    Row0136Part12.lo_sum,
    Row0136Part13.lo_sum,
    Row0136Part14.lo_sum,
    Row0136Part15.lo_sum,
    Row0136Part16.lo_sum,
    Row0136Part17.lo_sum,
    Row0136Part18.lo_sum,
    Row0136Part19.lo_sum,
    Row0136Part20.lo_sum,
    Row0136Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0136Part00.hi⟩,
  ⟨highNodesPart01, Row0136Part01.hi⟩,
  ⟨highNodesPart02, Row0136Part02.hi⟩,
  ⟨highNodesPart03, Row0136Part03.hi⟩,
  ⟨highNodesPart04, Row0136Part04.hi⟩,
  ⟨highNodesPart05, Row0136Part05.hi⟩,
  ⟨highNodesPart06, Row0136Part06.hi⟩,
  ⟨highNodesPart07, Row0136Part07.hi⟩,
  ⟨highNodesPart08, Row0136Part08.hi⟩,
  ⟨highNodesPart09, Row0136Part09.hi⟩,
  ⟨highNodesPart10, Row0136Part10.hi⟩,
  ⟨highNodesPart11, Row0136Part11.hi⟩,
  ⟨highNodesPart12, Row0136Part12.hi⟩,
  ⟨highNodesPart13, Row0136Part13.hi⟩,
  ⟨highNodesPart14, Row0136Part14.hi⟩,
  ⟨highNodesPart15, Row0136Part15.hi⟩,
  ⟨highNodesPart16, Row0136Part16.hi⟩,
  ⟨highNodesPart17, Row0136Part17.hi⟩,
  ⟨highNodesPart18, Row0136Part18.hi⟩,
  ⟨highNodesPart19, Row0136Part19.hi⟩,
  ⟨highNodesPart20, Row0136Part20.hi⟩,
  ⟨highNodesPart21, Row0136Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd8b41305dbd94f99169e924141e091caf618532a1424a9419e0808ad12ed2b225ae24817f624d600e17e828be6e8f3e73506e1f1b4f6f65082c991e5447ddb4c746775f1918da392ed4d7770b4983e12fec756d41c11ba6a3e780f94ce5fea0013ce1fea3ffe7d74b2b2595588d25c163ec5d3b842405f5b0784ebfd36b583903377db1c02d13305c28af78ec83739a1f97dcbca98e7b83c4b606a39fbbab5a26d61e24596e18fd0378243be399e857c9b67d7f1ce96e407eb36082ad4b33dccbddc1bfee4493548b3d5fc24bdf540d94e8974c7b3e7c4354c13160540da6023481846b60671665bae8da8399cbe249379dbfc692c5f853756fe32b99fd459715f3b7dd7eea6b72be88967a3fb709c9ef1f97c50e81aad2dce5d2da3ee6e2924adce7f90ed0cea615697b0621cb153d5cd508570b01ebff7ae398719c25db5e20592768859e3c12c639f671b6ef59c57a66d583cd0708303d478c0909336836301c38913e4c0153a13af18dfb486f892f5e6afa239e923eef4c37a9847486a583e9c3714ba4374201a91212fc94cd662a27847ae58cae6d8557a35996483b6b9b5696cacb61c3133f6d44ba3d6ae40fe8b (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0136Part00.hi_sum,
    Row0136Part01.hi_sum,
    Row0136Part02.hi_sum,
    Row0136Part03.hi_sum,
    Row0136Part04.hi_sum,
    Row0136Part05.hi_sum,
    Row0136Part06.hi_sum,
    Row0136Part07.hi_sum,
    Row0136Part08.hi_sum,
    Row0136Part09.hi_sum,
    Row0136Part10.hi_sum,
    Row0136Part11.hi_sum,
    Row0136Part12.hi_sum,
    Row0136Part13.hi_sum,
    Row0136Part14.hi_sum,
    Row0136Part15.hi_sum,
    Row0136Part16.hi_sum,
    Row0136Part17.hi_sum,
    Row0136Part18.hi_sum,
    Row0136Part19.hi_sum,
    Row0136Part20.hi_sum,
    Row0136Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (135 : Fin 1000) = true := by
  have hlo : (rowAt (135 : Fin 1000).val).lo = 0xd8b41305dbd94f99169e924141e091caf618532a1424a9419e0808ad12ed2b225ae24817f624d600e17e828be6e8f3e73506e1f1b4f6f65082c991e5447ddb4c746775f1918da392ed4d7770b4983e12fec756d41c11ba6a3e780f94ce5fea0013ce1fea3ffe7d74b2b2595588d25c163ec5d3b842405f5b0784ebfd36b583903377db1c02d13305c28af78ec83739a1f97dcbca98e7b83c4b606a39fbbab5a26d61e24596e18fd0378243be399e857c9b67d7f1ce96e407eb36082ad4b33dccbddc1bfee4493548b3d5fc24bdf540d94e8974c7b3e7c4354c13160540da6023481846b60671665bae8da8399cbe249379dbfc692c5f853756fe32b99fd459715f3b7dd7eea6b72be88967a3fb709c9ef1f97c50e81aad2dce5d2da3ee6e2924adce7f90ed0cea615697b0621cb153d5cd508570b01ebff7ae398719c25db5e20592768859e3c12c639f671b6ef59c57a66d583cd0708303d478c0909336836301c38913e4c0153a13af18dfb486f892f5e6afa239e923eef4c37a9847486a583e9c3714ba4374201a91212fc94cd662a27847ae58cae6d8557a35996483b6b9b5696cacb61c3133f6d44ba3d6ae40fe86 := by decide +kernel
  have hden : bracketDen (focusAt (135 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd8b41305dbd94f99169e924141e091caf618532a1424a9419e0808ad12ed2b225ae24817f624d600e17e828be6e8f3e73506e1f1b4f6f65082c991e5447ddb4c746775f1918da392ed4d7770b4983e12fec756d41c11ba6a3e780f94ce5fea0013ce1fea3ffe7d74b2b2595588d25c163ec5d3b842405f5b0784ebfd36b583903377db1c02d13305c28af78ec83739a1f97dcbca98e7b83c4b606a39fbbab5a26d61e24596e18fd0378243be399e857c9b67d7f1ce96e407eb36082ad4b33dccbddc1bfee4493548b3d5fc24bdf540d94e8974c7b3e7c4354c13160540da6023481846b60671665bae8da8399cbe249379dbfc692c5f853756fe32b99fd459715f3b7dd7eea6b72be88967a3fb709c9ef1f97c50e81aad2dce5d2da3ee6e2924adce7f90ed0cea615697b0621cb153d5cd508570b01ebff7ae398719c25db5e20592768859e3c12c639f671b6ef59c57a66d583cd0708303d478c0909336836301c38913e4c0153a13af18dfb486f892f5e6afa239e923eef4c37a9847486a583e9c3714ba4374201a91212fc94cd662a27847ae58cae6d8557a35996483b6b9b5696cacb61c3133f6d44ba3d6ae40fe86 : ℤ) + 5 = 0xd8b41305dbd94f99169e924141e091caf618532a1424a9419e0808ad12ed2b225ae24817f624d600e17e828be6e8f3e73506e1f1b4f6f65082c991e5447ddb4c746775f1918da392ed4d7770b4983e12fec756d41c11ba6a3e780f94ce5fea0013ce1fea3ffe7d74b2b2595588d25c163ec5d3b842405f5b0784ebfd36b583903377db1c02d13305c28af78ec83739a1f97dcbca98e7b83c4b606a39fbbab5a26d61e24596e18fd0378243be399e857c9b67d7f1ce96e407eb36082ad4b33dccbddc1bfee4493548b3d5fc24bdf540d94e8974c7b3e7c4354c13160540da6023481846b60671665bae8da8399cbe249379dbfc692c5f853756fe32b99fd459715f3b7dd7eea6b72be88967a3fb709c9ef1f97c50e81aad2dce5d2da3ee6e2924adce7f90ed0cea615697b0621cb153d5cd508570b01ebff7ae398719c25db5e20592768859e3c12c639f671b6ef59c57a66d583cd0708303d478c0909336836301c38913e4c0153a13af18dfb486f892f5e6afa239e923eef4c37a9847486a583e9c3714ba4374201a91212fc94cd662a27847ae58cae6d8557a35996483b6b9b5696cacb61c3133f6d44ba3d6ae40fe8b by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0136 :
    betaHardy (catalogLo (135 : Fin 1000)) * betaHardy (catalogHi (135 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
