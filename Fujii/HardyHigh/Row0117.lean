import Fujii.HardyHigh.Row0117Part00
import Fujii.HardyHigh.Row0117Part01
import Fujii.HardyHigh.Row0117Part02
import Fujii.HardyHigh.Row0117Part03
import Fujii.HardyHigh.Row0117Part04
import Fujii.HardyHigh.Row0117Part05
import Fujii.HardyHigh.Row0117Part06
import Fujii.HardyHigh.Row0117Part07
import Fujii.HardyHigh.Row0117Part08
import Fujii.HardyHigh.Row0117Part09
import Fujii.HardyHigh.Row0117Part10
import Fujii.HardyHigh.Row0117Part11
import Fujii.HardyHigh.Row0117Part12
import Fujii.HardyHigh.Row0117Part13
import Fujii.HardyHigh.Row0117Part14
import Fujii.HardyHigh.Row0117Part15
import Fujii.HardyHigh.Row0117Part16
import Fujii.HardyHigh.Row0117Part17
import Fujii.HardyHigh.Row0117Part18
import Fujii.HardyHigh.Row0117Part19
import Fujii.HardyHigh.Row0117Part20
import Fujii.HardyHigh.Row0117Part21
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
  ⟨highNodesPart00, Row0117Part00.lo⟩,
  ⟨highNodesPart01, Row0117Part01.lo⟩,
  ⟨highNodesPart02, Row0117Part02.lo⟩,
  ⟨highNodesPart03, Row0117Part03.lo⟩,
  ⟨highNodesPart04, Row0117Part04.lo⟩,
  ⟨highNodesPart05, Row0117Part05.lo⟩,
  ⟨highNodesPart06, Row0117Part06.lo⟩,
  ⟨highNodesPart07, Row0117Part07.lo⟩,
  ⟨highNodesPart08, Row0117Part08.lo⟩,
  ⟨highNodesPart09, Row0117Part09.lo⟩,
  ⟨highNodesPart10, Row0117Part10.lo⟩,
  ⟨highNodesPart11, Row0117Part11.lo⟩,
  ⟨highNodesPart12, Row0117Part12.lo⟩,
  ⟨highNodesPart13, Row0117Part13.lo⟩,
  ⟨highNodesPart14, Row0117Part14.lo⟩,
  ⟨highNodesPart15, Row0117Part15.lo⟩,
  ⟨highNodesPart16, Row0117Part16.lo⟩,
  ⟨highNodesPart17, Row0117Part17.lo⟩,
  ⟨highNodesPart18, Row0117Part18.lo⟩,
  ⟨highNodesPart19, Row0117Part19.lo⟩,
  ⟨highNodesPart20, Row0117Part20.lo⟩,
  ⟨highNodesPart21, Row0117Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc05c738827023fff2fc1e6a386a9a4b516a4cbf840f9d5f3dbfbe7e467027a0c35886fca358d60a1026c0e935ebadd1d10d626c99b27654f10424e1a6d1441bfc8bdc7a03c592e9ca5c213b39cdc5c2f640be56508768ef2dd3799133334dfb037c9c222951a008696dc18c87efae88d8b75fe062c929ff1a33b76c18d67fb09fd767ec916a35252902ac393e4d31fd9f907d46f7ead77c486f44c9202a80aff1ce78676c076abe8e5bbb7c49e5e347f16e11a778aa80b4a23a748331a95fe7bfa4c538af35bb15411a7787255a8b4adb97250d3c83ce4b36f178c1652f7c3f1ca03f915f44846689d92ed0d2e0c8f0a247dca353a1a694d53bca38ed9478594568aeb6b14b3812e29549d364173522de2c6860fdb87cae8d2c3c84bb739c2532e432327018b7d547cfbf707693e62737798899d8fe6d080031a757abc35f6a46c90789e6ebf33cc311e225646d131e214927d007e17b2583ff2e2b82ba34b8bcb00ae2100ce12f7a3cf899aa6706a8f3e5c2d03f24b4450f50a4701bd5bf6513dfd01f72d1e53aa09a4dbcb786d7aaac1a2c43490cb9bb398d5af33721f6c78eaba5948bbd0e72c908901892c2c543422 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0117Part00.lo_sum,
    Row0117Part01.lo_sum,
    Row0117Part02.lo_sum,
    Row0117Part03.lo_sum,
    Row0117Part04.lo_sum,
    Row0117Part05.lo_sum,
    Row0117Part06.lo_sum,
    Row0117Part07.lo_sum,
    Row0117Part08.lo_sum,
    Row0117Part09.lo_sum,
    Row0117Part10.lo_sum,
    Row0117Part11.lo_sum,
    Row0117Part12.lo_sum,
    Row0117Part13.lo_sum,
    Row0117Part14.lo_sum,
    Row0117Part15.lo_sum,
    Row0117Part16.lo_sum,
    Row0117Part17.lo_sum,
    Row0117Part18.lo_sum,
    Row0117Part19.lo_sum,
    Row0117Part20.lo_sum,
    Row0117Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0117Part00.hi⟩,
  ⟨highNodesPart01, Row0117Part01.hi⟩,
  ⟨highNodesPart02, Row0117Part02.hi⟩,
  ⟨highNodesPart03, Row0117Part03.hi⟩,
  ⟨highNodesPart04, Row0117Part04.hi⟩,
  ⟨highNodesPart05, Row0117Part05.hi⟩,
  ⟨highNodesPart06, Row0117Part06.hi⟩,
  ⟨highNodesPart07, Row0117Part07.hi⟩,
  ⟨highNodesPart08, Row0117Part08.hi⟩,
  ⟨highNodesPart09, Row0117Part09.hi⟩,
  ⟨highNodesPart10, Row0117Part10.hi⟩,
  ⟨highNodesPart11, Row0117Part11.hi⟩,
  ⟨highNodesPart12, Row0117Part12.hi⟩,
  ⟨highNodesPart13, Row0117Part13.hi⟩,
  ⟨highNodesPart14, Row0117Part14.hi⟩,
  ⟨highNodesPart15, Row0117Part15.hi⟩,
  ⟨highNodesPart16, Row0117Part16.hi⟩,
  ⟨highNodesPart17, Row0117Part17.hi⟩,
  ⟨highNodesPart18, Row0117Part18.hi⟩,
  ⟨highNodesPart19, Row0117Part19.hi⟩,
  ⟨highNodesPart20, Row0117Part20.hi⟩,
  ⟨highNodesPart21, Row0117Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc05c738827023fff2fc1e6a386a9a4b516a4cbf840f9d5f3dbfbe7e467027a0c35886fca358d60a1026c0e935ebadd1d10d626c99b27654f10424e1a6d1441bfc8bdc7a03c592e9ca5c213b39cdc5c2f640be56508768ef2dd3799133334dfb037c9c222951a008696dc18c87efae88d8b75fe062c929ff1a33b76c18d67fb09fd767ec916a35252902ac393e4d31fd9f907d46f7ead77c486f44c9202a80aff1ce78676c076abe8e5bbb7c49e5e347f16e11a778aa80b4a23a748331a95fe7bfa4c538af35bb15411a7787255a8b4adb97250d3c83ce4b36f178c1652f7c3f1ca03f915f44846689d92ed0d2e0c8f0a247dca353a1a694d53bca38ed9478594568aeb6b14b3812e29549d364173522de2c6860fdb87cae8d2c3c84bb739c2532e432327018b7d547cfbf707693e62737798899d8fe6d080031a757abc35f6a46c90789e6ebf33cc311e225646d131e214927d007e17b2583ff2e2b82ba34b8bcb00ae2100ce12f7a3cf899aa6706a8f3e5c2d03f24b4450f50a4701bd5bf6513dfd01f72d1e53aa09a4dbcb786d7aaac1a2c43490cb9bb398d5af33721f6c78eaba5948bbd0e72c908901892c2c543427 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0117Part00.hi_sum,
    Row0117Part01.hi_sum,
    Row0117Part02.hi_sum,
    Row0117Part03.hi_sum,
    Row0117Part04.hi_sum,
    Row0117Part05.hi_sum,
    Row0117Part06.hi_sum,
    Row0117Part07.hi_sum,
    Row0117Part08.hi_sum,
    Row0117Part09.hi_sum,
    Row0117Part10.hi_sum,
    Row0117Part11.hi_sum,
    Row0117Part12.hi_sum,
    Row0117Part13.hi_sum,
    Row0117Part14.hi_sum,
    Row0117Part15.hi_sum,
    Row0117Part16.hi_sum,
    Row0117Part17.hi_sum,
    Row0117Part18.hi_sum,
    Row0117Part19.hi_sum,
    Row0117Part20.hi_sum,
    Row0117Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (116 : Fin 1000) = true := by
  have hlo : (rowAt (116 : Fin 1000).val).lo = 0xc05c738827023fff2fc1e6a386a9a4b516a4cbf840f9d5f3dbfbe7e467027a0c35886fca358d60a1026c0e935ebadd1d10d626c99b27654f10424e1a6d1441bfc8bdc7a03c592e9ca5c213b39cdc5c2f640be56508768ef2dd3799133334dfb037c9c222951a008696dc18c87efae88d8b75fe062c929ff1a33b76c18d67fb09fd767ec916a35252902ac393e4d31fd9f907d46f7ead77c486f44c9202a80aff1ce78676c076abe8e5bbb7c49e5e347f16e11a778aa80b4a23a748331a95fe7bfa4c538af35bb15411a7787255a8b4adb97250d3c83ce4b36f178c1652f7c3f1ca03f915f44846689d92ed0d2e0c8f0a247dca353a1a694d53bca38ed9478594568aeb6b14b3812e29549d364173522de2c6860fdb87cae8d2c3c84bb739c2532e432327018b7d547cfbf707693e62737798899d8fe6d080031a757abc35f6a46c90789e6ebf33cc311e225646d131e214927d007e17b2583ff2e2b82ba34b8bcb00ae2100ce12f7a3cf899aa6706a8f3e5c2d03f24b4450f50a4701bd5bf6513dfd01f72d1e53aa09a4dbcb786d7aaac1a2c43490cb9bb398d5af33721f6c78eaba5948bbd0e72c908901892c2c543422 := by decide +kernel
  have hden : bracketDen (focusAt (116 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc05c738827023fff2fc1e6a386a9a4b516a4cbf840f9d5f3dbfbe7e467027a0c35886fca358d60a1026c0e935ebadd1d10d626c99b27654f10424e1a6d1441bfc8bdc7a03c592e9ca5c213b39cdc5c2f640be56508768ef2dd3799133334dfb037c9c222951a008696dc18c87efae88d8b75fe062c929ff1a33b76c18d67fb09fd767ec916a35252902ac393e4d31fd9f907d46f7ead77c486f44c9202a80aff1ce78676c076abe8e5bbb7c49e5e347f16e11a778aa80b4a23a748331a95fe7bfa4c538af35bb15411a7787255a8b4adb97250d3c83ce4b36f178c1652f7c3f1ca03f915f44846689d92ed0d2e0c8f0a247dca353a1a694d53bca38ed9478594568aeb6b14b3812e29549d364173522de2c6860fdb87cae8d2c3c84bb739c2532e432327018b7d547cfbf707693e62737798899d8fe6d080031a757abc35f6a46c90789e6ebf33cc311e225646d131e214927d007e17b2583ff2e2b82ba34b8bcb00ae2100ce12f7a3cf899aa6706a8f3e5c2d03f24b4450f50a4701bd5bf6513dfd01f72d1e53aa09a4dbcb786d7aaac1a2c43490cb9bb398d5af33721f6c78eaba5948bbd0e72c908901892c2c543422 : ℤ) + 5 = 0xc05c738827023fff2fc1e6a386a9a4b516a4cbf840f9d5f3dbfbe7e467027a0c35886fca358d60a1026c0e935ebadd1d10d626c99b27654f10424e1a6d1441bfc8bdc7a03c592e9ca5c213b39cdc5c2f640be56508768ef2dd3799133334dfb037c9c222951a008696dc18c87efae88d8b75fe062c929ff1a33b76c18d67fb09fd767ec916a35252902ac393e4d31fd9f907d46f7ead77c486f44c9202a80aff1ce78676c076abe8e5bbb7c49e5e347f16e11a778aa80b4a23a748331a95fe7bfa4c538af35bb15411a7787255a8b4adb97250d3c83ce4b36f178c1652f7c3f1ca03f915f44846689d92ed0d2e0c8f0a247dca353a1a694d53bca38ed9478594568aeb6b14b3812e29549d364173522de2c6860fdb87cae8d2c3c84bb739c2532e432327018b7d547cfbf707693e62737798899d8fe6d080031a757abc35f6a46c90789e6ebf33cc311e225646d131e214927d007e17b2583ff2e2b82ba34b8bcb00ae2100ce12f7a3cf899aa6706a8f3e5c2d03f24b4450f50a4701bd5bf6513dfd01f72d1e53aa09a4dbcb786d7aaac1a2c43490cb9bb398d5af33721f6c78eaba5948bbd0e72c908901892c2c543427 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0117 :
    betaHardy (catalogLo (116 : Fin 1000)) * betaHardy (catalogHi (116 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
