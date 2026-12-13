import Fujii.HardyHigh.Row0093Part00
import Fujii.HardyHigh.Row0093Part01
import Fujii.HardyHigh.Row0093Part02
import Fujii.HardyHigh.Row0093Part03
import Fujii.HardyHigh.Row0093Part04
import Fujii.HardyHigh.Row0093Part05
import Fujii.HardyHigh.Row0093Part06
import Fujii.HardyHigh.Row0093Part07
import Fujii.HardyHigh.Row0093Part08
import Fujii.HardyHigh.Row0093Part09
import Fujii.HardyHigh.Row0093Part10
import Fujii.HardyHigh.Row0093Part11
import Fujii.HardyHigh.Row0093Part12
import Fujii.HardyHigh.Row0093Part13
import Fujii.HardyHigh.Row0093Part14
import Fujii.HardyHigh.Row0093Part15
import Fujii.HardyHigh.Row0093Part16
import Fujii.HardyHigh.Row0093Part17
import Fujii.HardyHigh.Row0093Part18
import Fujii.HardyHigh.Row0093Part19
import Fujii.HardyHigh.Row0093Part20
import Fujii.HardyHigh.Row0093Part21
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
  ⟨highNodesPart00, Row0093Part00.lo⟩,
  ⟨highNodesPart01, Row0093Part01.lo⟩,
  ⟨highNodesPart02, Row0093Part02.lo⟩,
  ⟨highNodesPart03, Row0093Part03.lo⟩,
  ⟨highNodesPart04, Row0093Part04.lo⟩,
  ⟨highNodesPart05, Row0093Part05.lo⟩,
  ⟨highNodesPart06, Row0093Part06.lo⟩,
  ⟨highNodesPart07, Row0093Part07.lo⟩,
  ⟨highNodesPart08, Row0093Part08.lo⟩,
  ⟨highNodesPart09, Row0093Part09.lo⟩,
  ⟨highNodesPart10, Row0093Part10.lo⟩,
  ⟨highNodesPart11, Row0093Part11.lo⟩,
  ⟨highNodesPart12, Row0093Part12.lo⟩,
  ⟨highNodesPart13, Row0093Part13.lo⟩,
  ⟨highNodesPart14, Row0093Part14.lo⟩,
  ⟨highNodesPart15, Row0093Part15.lo⟩,
  ⟨highNodesPart16, Row0093Part16.lo⟩,
  ⟨highNodesPart17, Row0093Part17.lo⟩,
  ⟨highNodesPart18, Row0093Part18.lo⟩,
  ⟨highNodesPart19, Row0093Part19.lo⟩,
  ⟨highNodesPart20, Row0093Part20.lo⟩,
  ⟨highNodesPart21, Row0093Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa03c8a38c5a7dda921aaf335ed6a80ada62960e37089c9d1d392e252e542bb8e1eb3d90f6f4bc9dfd4025c0bbfde7072a24dfbd13d80e1971ebf2b810b29d05e82fe13763626d85cbc7e74a3f00c7d61a4acd9cb8622bb8733919e142a60281c9546ee37cad2491146e6f02ca27ccfa0960620171dffca520626a207b68270f3c4d52b01f4ab52d1caa8e9b7142e8270007a0c143cd5674824056c4b93e60937b87c1c9d3f84216b3c6f6be1774ff0ec864cc421e398a0c4e0717630be83de1be535a5cebea9e008231bfb932196a4a4e8c6ab5b4aee590f995c591a308695b01ca2783137dcd0026c67cf61d6c64cf9f1d3bbe1e523659b07ee9fd6edb3c4297cc9544b48f54fbaa7c3cf991d7e08bb98f55d0264702c61d5a331ea10648ca2e2f9342ab75919476f184792e0376d186ca350a44adbb7144d08b6b33924ff9a582c0fe76e76cc6f8cb480cebaae04305c7932b998f7741568aa372151c8c939537c4634ed2f47c5428be88f67905a9d1ba2743bc2f610d3af09b6818e3b43e37370511accd7e033df1a3c7bfdf65523f8de02250979638505c4039bec306aa553aae83021d6bce27550d5632c9cb91380 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0093Part00.lo_sum,
    Row0093Part01.lo_sum,
    Row0093Part02.lo_sum,
    Row0093Part03.lo_sum,
    Row0093Part04.lo_sum,
    Row0093Part05.lo_sum,
    Row0093Part06.lo_sum,
    Row0093Part07.lo_sum,
    Row0093Part08.lo_sum,
    Row0093Part09.lo_sum,
    Row0093Part10.lo_sum,
    Row0093Part11.lo_sum,
    Row0093Part12.lo_sum,
    Row0093Part13.lo_sum,
    Row0093Part14.lo_sum,
    Row0093Part15.lo_sum,
    Row0093Part16.lo_sum,
    Row0093Part17.lo_sum,
    Row0093Part18.lo_sum,
    Row0093Part19.lo_sum,
    Row0093Part20.lo_sum,
    Row0093Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0093Part00.hi⟩,
  ⟨highNodesPart01, Row0093Part01.hi⟩,
  ⟨highNodesPart02, Row0093Part02.hi⟩,
  ⟨highNodesPart03, Row0093Part03.hi⟩,
  ⟨highNodesPart04, Row0093Part04.hi⟩,
  ⟨highNodesPart05, Row0093Part05.hi⟩,
  ⟨highNodesPart06, Row0093Part06.hi⟩,
  ⟨highNodesPart07, Row0093Part07.hi⟩,
  ⟨highNodesPart08, Row0093Part08.hi⟩,
  ⟨highNodesPart09, Row0093Part09.hi⟩,
  ⟨highNodesPart10, Row0093Part10.hi⟩,
  ⟨highNodesPart11, Row0093Part11.hi⟩,
  ⟨highNodesPart12, Row0093Part12.hi⟩,
  ⟨highNodesPart13, Row0093Part13.hi⟩,
  ⟨highNodesPart14, Row0093Part14.hi⟩,
  ⟨highNodesPart15, Row0093Part15.hi⟩,
  ⟨highNodesPart16, Row0093Part16.hi⟩,
  ⟨highNodesPart17, Row0093Part17.hi⟩,
  ⟨highNodesPart18, Row0093Part18.hi⟩,
  ⟨highNodesPart19, Row0093Part19.hi⟩,
  ⟨highNodesPart20, Row0093Part20.hi⟩,
  ⟨highNodesPart21, Row0093Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa03c8a38c5a7dda921aaf335ed6a80ada62960e37089c9d1d392e252e542bb8e1eb3d90f6f4bc9dfd4025c0bbfde7072a24dfbd13d80e1971ebf2b810b29d05e82fe13763626d85cbc7e74a3f00c7d61a4acd9cb8622bb8733919e142a60281c9546ee37cad2491146e6f02ca27ccfa0960620171dffca520626a207b68270f3c4d52b01f4ab52d1caa8e9b7142e8270007a0c143cd5674824056c4b93e60937b87c1c9d3f84216b3c6f6be1774ff0ec864cc421e398a0c4e0717630be83de1be535a5cebea9e008231bfb932196a4a4e8c6ab5b4aee590f995c591a308695b01ca2783137dcd0026c67cf61d6c64cf9f1d3bbe1e523659b07ee9fd6edb3c4297cc9544b48f54fbaa7c3cf991d7e08bb98f55d0264702c61d5a331ea10648ca2e2f9342ab75919476f184792e0376d186ca350a44adbb7144d08b6b33924ff9a582c0fe76e76cc6f8cb480cebaae04305c7932b998f7741568aa372151c8c939537c4634ed2f47c5428be88f67905a9d1ba2743bc2f610d3af09b6818e3b43e37370511accd7e033df1a3c7bfdf65523f8de02250979638505c4039bec306aa553aae83021d6bce27550d5632c9cb91385 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0093Part00.hi_sum,
    Row0093Part01.hi_sum,
    Row0093Part02.hi_sum,
    Row0093Part03.hi_sum,
    Row0093Part04.hi_sum,
    Row0093Part05.hi_sum,
    Row0093Part06.hi_sum,
    Row0093Part07.hi_sum,
    Row0093Part08.hi_sum,
    Row0093Part09.hi_sum,
    Row0093Part10.hi_sum,
    Row0093Part11.hi_sum,
    Row0093Part12.hi_sum,
    Row0093Part13.hi_sum,
    Row0093Part14.hi_sum,
    Row0093Part15.hi_sum,
    Row0093Part16.hi_sum,
    Row0093Part17.hi_sum,
    Row0093Part18.hi_sum,
    Row0093Part19.hi_sum,
    Row0093Part20.hi_sum,
    Row0093Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (92 : Fin 1000) = true := by
  have hlo : (rowAt (92 : Fin 1000).val).lo = 0xa03c8a38c5a7dda921aaf335ed6a80ada62960e37089c9d1d392e252e542bb8e1eb3d90f6f4bc9dfd4025c0bbfde7072a24dfbd13d80e1971ebf2b810b29d05e82fe13763626d85cbc7e74a3f00c7d61a4acd9cb8622bb8733919e142a60281c9546ee37cad2491146e6f02ca27ccfa0960620171dffca520626a207b68270f3c4d52b01f4ab52d1caa8e9b7142e8270007a0c143cd5674824056c4b93e60937b87c1c9d3f84216b3c6f6be1774ff0ec864cc421e398a0c4e0717630be83de1be535a5cebea9e008231bfb932196a4a4e8c6ab5b4aee590f995c591a308695b01ca2783137dcd0026c67cf61d6c64cf9f1d3bbe1e523659b07ee9fd6edb3c4297cc9544b48f54fbaa7c3cf991d7e08bb98f55d0264702c61d5a331ea10648ca2e2f9342ab75919476f184792e0376d186ca350a44adbb7144d08b6b33924ff9a582c0fe76e76cc6f8cb480cebaae04305c7932b998f7741568aa372151c8c939537c4634ed2f47c5428be88f67905a9d1ba2743bc2f610d3af09b6818e3b43e37370511accd7e033df1a3c7bfdf65523f8de02250979638505c4039bec306aa553aae83021d6bce27550d5632c9cb91380 := by decide +kernel
  have hden : bracketDen (focusAt (92 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa03c8a38c5a7dda921aaf335ed6a80ada62960e37089c9d1d392e252e542bb8e1eb3d90f6f4bc9dfd4025c0bbfde7072a24dfbd13d80e1971ebf2b810b29d05e82fe13763626d85cbc7e74a3f00c7d61a4acd9cb8622bb8733919e142a60281c9546ee37cad2491146e6f02ca27ccfa0960620171dffca520626a207b68270f3c4d52b01f4ab52d1caa8e9b7142e8270007a0c143cd5674824056c4b93e60937b87c1c9d3f84216b3c6f6be1774ff0ec864cc421e398a0c4e0717630be83de1be535a5cebea9e008231bfb932196a4a4e8c6ab5b4aee590f995c591a308695b01ca2783137dcd0026c67cf61d6c64cf9f1d3bbe1e523659b07ee9fd6edb3c4297cc9544b48f54fbaa7c3cf991d7e08bb98f55d0264702c61d5a331ea10648ca2e2f9342ab75919476f184792e0376d186ca350a44adbb7144d08b6b33924ff9a582c0fe76e76cc6f8cb480cebaae04305c7932b998f7741568aa372151c8c939537c4634ed2f47c5428be88f67905a9d1ba2743bc2f610d3af09b6818e3b43e37370511accd7e033df1a3c7bfdf65523f8de02250979638505c4039bec306aa553aae83021d6bce27550d5632c9cb91380 : ℤ) + 5 = 0xa03c8a38c5a7dda921aaf335ed6a80ada62960e37089c9d1d392e252e542bb8e1eb3d90f6f4bc9dfd4025c0bbfde7072a24dfbd13d80e1971ebf2b810b29d05e82fe13763626d85cbc7e74a3f00c7d61a4acd9cb8622bb8733919e142a60281c9546ee37cad2491146e6f02ca27ccfa0960620171dffca520626a207b68270f3c4d52b01f4ab52d1caa8e9b7142e8270007a0c143cd5674824056c4b93e60937b87c1c9d3f84216b3c6f6be1774ff0ec864cc421e398a0c4e0717630be83de1be535a5cebea9e008231bfb932196a4a4e8c6ab5b4aee590f995c591a308695b01ca2783137dcd0026c67cf61d6c64cf9f1d3bbe1e523659b07ee9fd6edb3c4297cc9544b48f54fbaa7c3cf991d7e08bb98f55d0264702c61d5a331ea10648ca2e2f9342ab75919476f184792e0376d186ca350a44adbb7144d08b6b33924ff9a582c0fe76e76cc6f8cb480cebaae04305c7932b998f7741568aa372151c8c939537c4634ed2f47c5428be88f67905a9d1ba2743bc2f610d3af09b6818e3b43e37370511accd7e033df1a3c7bfdf65523f8de02250979638505c4039bec306aa553aae83021d6bce27550d5632c9cb91385 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0093 :
    betaHardy (catalogLo (92 : Fin 1000)) * betaHardy (catalogHi (92 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
