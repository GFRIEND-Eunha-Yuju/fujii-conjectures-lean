import Fujii.HardyHigh.Row0142Part00
import Fujii.HardyHigh.Row0142Part01
import Fujii.HardyHigh.Row0142Part02
import Fujii.HardyHigh.Row0142Part03
import Fujii.HardyHigh.Row0142Part04
import Fujii.HardyHigh.Row0142Part05
import Fujii.HardyHigh.Row0142Part06
import Fujii.HardyHigh.Row0142Part07
import Fujii.HardyHigh.Row0142Part08
import Fujii.HardyHigh.Row0142Part09
import Fujii.HardyHigh.Row0142Part10
import Fujii.HardyHigh.Row0142Part11
import Fujii.HardyHigh.Row0142Part12
import Fujii.HardyHigh.Row0142Part13
import Fujii.HardyHigh.Row0142Part14
import Fujii.HardyHigh.Row0142Part15
import Fujii.HardyHigh.Row0142Part16
import Fujii.HardyHigh.Row0142Part17
import Fujii.HardyHigh.Row0142Part18
import Fujii.HardyHigh.Row0142Part19
import Fujii.HardyHigh.Row0142Part20
import Fujii.HardyHigh.Row0142Part21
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
  ⟨highNodesPart00, Row0142Part00.lo⟩,
  ⟨highNodesPart01, Row0142Part01.lo⟩,
  ⟨highNodesPart02, Row0142Part02.lo⟩,
  ⟨highNodesPart03, Row0142Part03.lo⟩,
  ⟨highNodesPart04, Row0142Part04.lo⟩,
  ⟨highNodesPart05, Row0142Part05.lo⟩,
  ⟨highNodesPart06, Row0142Part06.lo⟩,
  ⟨highNodesPart07, Row0142Part07.lo⟩,
  ⟨highNodesPart08, Row0142Part08.lo⟩,
  ⟨highNodesPart09, Row0142Part09.lo⟩,
  ⟨highNodesPart10, Row0142Part10.lo⟩,
  ⟨highNodesPart11, Row0142Part11.lo⟩,
  ⟨highNodesPart12, Row0142Part12.lo⟩,
  ⟨highNodesPart13, Row0142Part13.lo⟩,
  ⟨highNodesPart14, Row0142Part14.lo⟩,
  ⟨highNodesPart15, Row0142Part15.lo⟩,
  ⟨highNodesPart16, Row0142Part16.lo⟩,
  ⟨highNodesPart17, Row0142Part17.lo⟩,
  ⟨highNodesPart18, Row0142Part18.lo⟩,
  ⟨highNodesPart19, Row0142Part19.lo⟩,
  ⟨highNodesPart20, Row0142Part20.lo⟩,
  ⟨highNodesPart21, Row0142Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe01f4b05840b4c6233ad1ee613df614cebb0d6c596a1f541e7259d1c99d889641faa355f8baed6cf7ab6ed37363bcfe76d9904064526059ca25336bb1b22dc12018c57e88f7c25ecdf752bf57e2758eb2b879f6111a778459d65fd64ac34d9d007eed43a624c6134dc493662b549aa643834edde48d60cfa89fa61600440464d0ff28de5997cce1984fa10f2ef32e666b047cbf7bbc73a192acf946f3a54e827183ba0374aaf30cc70f5f11d06ad0b72b94cf4bc3f5f591590a04181cccf506951cc94e4ce421e33d0eede07fb89464e25c4f43a4e73379359f6af63d8efd8a92b59d6a101b44c4d8ecd640afd4001d71a0634b674b994f21ed52a9b12660fa1d4f94cba8ba3c465bb105f26897ef9da06215dd1837350ff22de0a945dcd03fde78c210e1a3dd87103e394032e2e6dc0fd0eb2ef5f7621bff5c0ddc5dd1eddc8ce06bc03260def305f7f8598ce88ff317e70014459d296fc3f9f537529bf63725e9edb38c71def88a7e19716b51984e13f5dee344d193c39339b11b385bfd11d2f2ca27e68710484293ae93d7abaaa1d45dd3f2d121b5eab2ff91e4ed24b5741476f750e9a24f35be0b8de841f89675be2 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0142Part00.lo_sum,
    Row0142Part01.lo_sum,
    Row0142Part02.lo_sum,
    Row0142Part03.lo_sum,
    Row0142Part04.lo_sum,
    Row0142Part05.lo_sum,
    Row0142Part06.lo_sum,
    Row0142Part07.lo_sum,
    Row0142Part08.lo_sum,
    Row0142Part09.lo_sum,
    Row0142Part10.lo_sum,
    Row0142Part11.lo_sum,
    Row0142Part12.lo_sum,
    Row0142Part13.lo_sum,
    Row0142Part14.lo_sum,
    Row0142Part15.lo_sum,
    Row0142Part16.lo_sum,
    Row0142Part17.lo_sum,
    Row0142Part18.lo_sum,
    Row0142Part19.lo_sum,
    Row0142Part20.lo_sum,
    Row0142Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0142Part00.hi⟩,
  ⟨highNodesPart01, Row0142Part01.hi⟩,
  ⟨highNodesPart02, Row0142Part02.hi⟩,
  ⟨highNodesPart03, Row0142Part03.hi⟩,
  ⟨highNodesPart04, Row0142Part04.hi⟩,
  ⟨highNodesPart05, Row0142Part05.hi⟩,
  ⟨highNodesPart06, Row0142Part06.hi⟩,
  ⟨highNodesPart07, Row0142Part07.hi⟩,
  ⟨highNodesPart08, Row0142Part08.hi⟩,
  ⟨highNodesPart09, Row0142Part09.hi⟩,
  ⟨highNodesPart10, Row0142Part10.hi⟩,
  ⟨highNodesPart11, Row0142Part11.hi⟩,
  ⟨highNodesPart12, Row0142Part12.hi⟩,
  ⟨highNodesPart13, Row0142Part13.hi⟩,
  ⟨highNodesPart14, Row0142Part14.hi⟩,
  ⟨highNodesPart15, Row0142Part15.hi⟩,
  ⟨highNodesPart16, Row0142Part16.hi⟩,
  ⟨highNodesPart17, Row0142Part17.hi⟩,
  ⟨highNodesPart18, Row0142Part18.hi⟩,
  ⟨highNodesPart19, Row0142Part19.hi⟩,
  ⟨highNodesPart20, Row0142Part20.hi⟩,
  ⟨highNodesPart21, Row0142Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe01f4b05840b4c6233ad1ee613df614cebb0d6c596a1f541e7259d1c99d889641faa355f8baed6cf7ab6ed37363bcfe76d9904064526059ca25336bb1b22dc12018c57e88f7c25ecdf752bf57e2758eb2b879f6111a778459d65fd64ac34d9d007eed43a624c6134dc493662b549aa643834edde48d60cfa89fa61600440464d0ff28de5997cce1984fa10f2ef32e666b047cbf7bbc73a192acf946f3a54e827183ba0374aaf30cc70f5f11d06ad0b72b94cf4bc3f5f591590a04181cccf506951cc94e4ce421e33d0eede07fb89464e25c4f43a4e73379359f6af63d8efd8a92b59d6a101b44c4d8ecd640afd4001d71a0634b674b994f21ed52a9b12660fa1d4f94cba8ba3c465bb105f26897ef9da06215dd1837350ff22de0a945dcd03fde78c210e1a3dd87103e394032e2e6dc0fd0eb2ef5f7621bff5c0ddc5dd1eddc8ce06bc03260def305f7f8598ce88ff317e70014459d296fc3f9f537529bf63725e9edb38c71def88a7e19716b51984e13f5dee344d193c39339b11b385bfd11d2f2ca27e68710484293ae93d7abaaa1d45dd3f2d121b5eab2ff91e4ed24b5741476f750e9a24f35be0b8de841f89675be7 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0142Part00.hi_sum,
    Row0142Part01.hi_sum,
    Row0142Part02.hi_sum,
    Row0142Part03.hi_sum,
    Row0142Part04.hi_sum,
    Row0142Part05.hi_sum,
    Row0142Part06.hi_sum,
    Row0142Part07.hi_sum,
    Row0142Part08.hi_sum,
    Row0142Part09.hi_sum,
    Row0142Part10.hi_sum,
    Row0142Part11.hi_sum,
    Row0142Part12.hi_sum,
    Row0142Part13.hi_sum,
    Row0142Part14.hi_sum,
    Row0142Part15.hi_sum,
    Row0142Part16.hi_sum,
    Row0142Part17.hi_sum,
    Row0142Part18.hi_sum,
    Row0142Part19.hi_sum,
    Row0142Part20.hi_sum,
    Row0142Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (141 : Fin 1000) = true := by
  have hlo : (rowAt (141 : Fin 1000).val).lo = 0xe01f4b05840b4c6233ad1ee613df614cebb0d6c596a1f541e7259d1c99d889641faa355f8baed6cf7ab6ed37363bcfe76d9904064526059ca25336bb1b22dc12018c57e88f7c25ecdf752bf57e2758eb2b879f6111a778459d65fd64ac34d9d007eed43a624c6134dc493662b549aa643834edde48d60cfa89fa61600440464d0ff28de5997cce1984fa10f2ef32e666b047cbf7bbc73a192acf946f3a54e827183ba0374aaf30cc70f5f11d06ad0b72b94cf4bc3f5f591590a04181cccf506951cc94e4ce421e33d0eede07fb89464e25c4f43a4e73379359f6af63d8efd8a92b59d6a101b44c4d8ecd640afd4001d71a0634b674b994f21ed52a9b12660fa1d4f94cba8ba3c465bb105f26897ef9da06215dd1837350ff22de0a945dcd03fde78c210e1a3dd87103e394032e2e6dc0fd0eb2ef5f7621bff5c0ddc5dd1eddc8ce06bc03260def305f7f8598ce88ff317e70014459d296fc3f9f537529bf63725e9edb38c71def88a7e19716b51984e13f5dee344d193c39339b11b385bfd11d2f2ca27e68710484293ae93d7abaaa1d45dd3f2d121b5eab2ff91e4ed24b5741476f750e9a24f35be0b8de841f89675be2 := by decide +kernel
  have hden : bracketDen (focusAt (141 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe01f4b05840b4c6233ad1ee613df614cebb0d6c596a1f541e7259d1c99d889641faa355f8baed6cf7ab6ed37363bcfe76d9904064526059ca25336bb1b22dc12018c57e88f7c25ecdf752bf57e2758eb2b879f6111a778459d65fd64ac34d9d007eed43a624c6134dc493662b549aa643834edde48d60cfa89fa61600440464d0ff28de5997cce1984fa10f2ef32e666b047cbf7bbc73a192acf946f3a54e827183ba0374aaf30cc70f5f11d06ad0b72b94cf4bc3f5f591590a04181cccf506951cc94e4ce421e33d0eede07fb89464e25c4f43a4e73379359f6af63d8efd8a92b59d6a101b44c4d8ecd640afd4001d71a0634b674b994f21ed52a9b12660fa1d4f94cba8ba3c465bb105f26897ef9da06215dd1837350ff22de0a945dcd03fde78c210e1a3dd87103e394032e2e6dc0fd0eb2ef5f7621bff5c0ddc5dd1eddc8ce06bc03260def305f7f8598ce88ff317e70014459d296fc3f9f537529bf63725e9edb38c71def88a7e19716b51984e13f5dee344d193c39339b11b385bfd11d2f2ca27e68710484293ae93d7abaaa1d45dd3f2d121b5eab2ff91e4ed24b5741476f750e9a24f35be0b8de841f89675be2 : ℤ) + 5 = 0xe01f4b05840b4c6233ad1ee613df614cebb0d6c596a1f541e7259d1c99d889641faa355f8baed6cf7ab6ed37363bcfe76d9904064526059ca25336bb1b22dc12018c57e88f7c25ecdf752bf57e2758eb2b879f6111a778459d65fd64ac34d9d007eed43a624c6134dc493662b549aa643834edde48d60cfa89fa61600440464d0ff28de5997cce1984fa10f2ef32e666b047cbf7bbc73a192acf946f3a54e827183ba0374aaf30cc70f5f11d06ad0b72b94cf4bc3f5f591590a04181cccf506951cc94e4ce421e33d0eede07fb89464e25c4f43a4e73379359f6af63d8efd8a92b59d6a101b44c4d8ecd640afd4001d71a0634b674b994f21ed52a9b12660fa1d4f94cba8ba3c465bb105f26897ef9da06215dd1837350ff22de0a945dcd03fde78c210e1a3dd87103e394032e2e6dc0fd0eb2ef5f7621bff5c0ddc5dd1eddc8ce06bc03260def305f7f8598ce88ff317e70014459d296fc3f9f537529bf63725e9edb38c71def88a7e19716b51984e13f5dee344d193c39339b11b385bfd11d2f2ca27e68710484293ae93d7abaaa1d45dd3f2d121b5eab2ff91e4ed24b5741476f750e9a24f35be0b8de841f89675be7 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0142 :
    betaHardy (catalogLo (141 : Fin 1000)) * betaHardy (catalogHi (141 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
