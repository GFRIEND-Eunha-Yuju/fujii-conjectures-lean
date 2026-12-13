import Fujii.HardyHigh.Row0147Part00
import Fujii.HardyHigh.Row0147Part01
import Fujii.HardyHigh.Row0147Part02
import Fujii.HardyHigh.Row0147Part03
import Fujii.HardyHigh.Row0147Part04
import Fujii.HardyHigh.Row0147Part05
import Fujii.HardyHigh.Row0147Part06
import Fujii.HardyHigh.Row0147Part07
import Fujii.HardyHigh.Row0147Part08
import Fujii.HardyHigh.Row0147Part09
import Fujii.HardyHigh.Row0147Part10
import Fujii.HardyHigh.Row0147Part11
import Fujii.HardyHigh.Row0147Part12
import Fujii.HardyHigh.Row0147Part13
import Fujii.HardyHigh.Row0147Part14
import Fujii.HardyHigh.Row0147Part15
import Fujii.HardyHigh.Row0147Part16
import Fujii.HardyHigh.Row0147Part17
import Fujii.HardyHigh.Row0147Part18
import Fujii.HardyHigh.Row0147Part19
import Fujii.HardyHigh.Row0147Part20
import Fujii.HardyHigh.Row0147Part21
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
  ⟨highNodesPart00, Row0147Part00.lo⟩,
  ⟨highNodesPart01, Row0147Part01.lo⟩,
  ⟨highNodesPart02, Row0147Part02.lo⟩,
  ⟨highNodesPart03, Row0147Part03.lo⟩,
  ⟨highNodesPart04, Row0147Part04.lo⟩,
  ⟨highNodesPart05, Row0147Part05.lo⟩,
  ⟨highNodesPart06, Row0147Part06.lo⟩,
  ⟨highNodesPart07, Row0147Part07.lo⟩,
  ⟨highNodesPart08, Row0147Part08.lo⟩,
  ⟨highNodesPart09, Row0147Part09.lo⟩,
  ⟨highNodesPart10, Row0147Part10.lo⟩,
  ⟨highNodesPart11, Row0147Part11.lo⟩,
  ⟨highNodesPart12, Row0147Part12.lo⟩,
  ⟨highNodesPart13, Row0147Part13.lo⟩,
  ⟨highNodesPart14, Row0147Part14.lo⟩,
  ⟨highNodesPart15, Row0147Part15.lo⟩,
  ⟨highNodesPart16, Row0147Part16.lo⟩,
  ⟨highNodesPart17, Row0147Part17.lo⟩,
  ⟨highNodesPart18, Row0147Part18.lo⟩,
  ⟨highNodesPart19, Row0147Part19.lo⟩,
  ⟨highNodesPart20, Row0147Part20.lo⟩,
  ⟨highNodesPart21, Row0147Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe65483700314ca233d0547ab1389ef7dc1697e353f287daf56a1ea8214ac20b64d9b5fac9117f634cab61b352b05912d67b4c57791c95a52ad80065323af8a506c1582774a1070c244db51375844716e5dc4102affb27d4ba3e66cbae2af6b8dc41cda20556e645ed081283be6b3d05b4fb49656989d704e9d819f3a8bbbfa8374bdcd5b2eb5db4c7c6b6b1ce6786eebf2d6ad67fec5e8aa38e611a6e89b3ba1c0f3c79adc5e35dc80a8a67406dad2516749800a43bcc50034351d17d4b17cd914b81568ebbae708526e0934b3d19c7d4a6d1391d84c66a9de8c0c7c0aa948fe9596869af23d6dc51e1bf42ea234dbb7a486027d4aa4a1c63eda43edb21a43be1b9faa358bac871278656ac980c79d70037631efdb74780d88d1c265c5586999d491c11502a75e5fcba19528664d43bbf08fa4fb6524934fec19539aefbf96741d6ab34d1c61e1b72c466317266a671559180bd3f449cb8c65d433a35f59c8d92714abf37314e301d36f86fa3a1b2aca055b9635fca103345f40e864064a9d90d7e8aa4ed9e6360451216ac3bd1d1762e92f913aeb6fcebb5f6c0fe835652fdbedd73caf67d2a9a85aa210372d8bfb8eae (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0147Part00.lo_sum,
    Row0147Part01.lo_sum,
    Row0147Part02.lo_sum,
    Row0147Part03.lo_sum,
    Row0147Part04.lo_sum,
    Row0147Part05.lo_sum,
    Row0147Part06.lo_sum,
    Row0147Part07.lo_sum,
    Row0147Part08.lo_sum,
    Row0147Part09.lo_sum,
    Row0147Part10.lo_sum,
    Row0147Part11.lo_sum,
    Row0147Part12.lo_sum,
    Row0147Part13.lo_sum,
    Row0147Part14.lo_sum,
    Row0147Part15.lo_sum,
    Row0147Part16.lo_sum,
    Row0147Part17.lo_sum,
    Row0147Part18.lo_sum,
    Row0147Part19.lo_sum,
    Row0147Part20.lo_sum,
    Row0147Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0147Part00.hi⟩,
  ⟨highNodesPart01, Row0147Part01.hi⟩,
  ⟨highNodesPart02, Row0147Part02.hi⟩,
  ⟨highNodesPart03, Row0147Part03.hi⟩,
  ⟨highNodesPart04, Row0147Part04.hi⟩,
  ⟨highNodesPart05, Row0147Part05.hi⟩,
  ⟨highNodesPart06, Row0147Part06.hi⟩,
  ⟨highNodesPart07, Row0147Part07.hi⟩,
  ⟨highNodesPart08, Row0147Part08.hi⟩,
  ⟨highNodesPart09, Row0147Part09.hi⟩,
  ⟨highNodesPart10, Row0147Part10.hi⟩,
  ⟨highNodesPart11, Row0147Part11.hi⟩,
  ⟨highNodesPart12, Row0147Part12.hi⟩,
  ⟨highNodesPart13, Row0147Part13.hi⟩,
  ⟨highNodesPart14, Row0147Part14.hi⟩,
  ⟨highNodesPart15, Row0147Part15.hi⟩,
  ⟨highNodesPart16, Row0147Part16.hi⟩,
  ⟨highNodesPart17, Row0147Part17.hi⟩,
  ⟨highNodesPart18, Row0147Part18.hi⟩,
  ⟨highNodesPart19, Row0147Part19.hi⟩,
  ⟨highNodesPart20, Row0147Part20.hi⟩,
  ⟨highNodesPart21, Row0147Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe65483700314ca233d0547ab1389ef7dc1697e353f287daf56a1ea8214ac20b64d9b5fac9117f634cab61b352b05912d67b4c57791c95a52ad80065323af8a506c1582774a1070c244db51375844716e5dc4102affb27d4ba3e66cbae2af6b8dc41cda20556e645ed081283be6b3d05b4fb49656989d704e9d819f3a8bbbfa8374bdcd5b2eb5db4c7c6b6b1ce6786eebf2d6ad67fec5e8aa38e611a6e89b3ba1c0f3c79adc5e35dc80a8a67406dad2516749800a43bcc50034351d17d4b17cd914b81568ebbae708526e0934b3d19c7d4a6d1391d84c66a9de8c0c7c0aa948fe9596869af23d6dc51e1bf42ea234dbb7a486027d4aa4a1c63eda43edb21a43be1b9faa358bac871278656ac980c79d70037631efdb74780d88d1c265c5586999d491c11502a75e5fcba19528664d43bbf08fa4fb6524934fec19539aefbf96741d6ab34d1c61e1b72c466317266a671559180bd3f449cb8c65d433a35f59c8d92714abf37314e301d36f86fa3a1b2aca055b9635fca103345f40e864064a9d90d7e8aa4ed9e6360451216ac3bd1d1762e92f913aeb6fcebb5f6c0fe835652fdbedd73caf67d2a9a85aa210372d8bfb8eb3 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0147Part00.hi_sum,
    Row0147Part01.hi_sum,
    Row0147Part02.hi_sum,
    Row0147Part03.hi_sum,
    Row0147Part04.hi_sum,
    Row0147Part05.hi_sum,
    Row0147Part06.hi_sum,
    Row0147Part07.hi_sum,
    Row0147Part08.hi_sum,
    Row0147Part09.hi_sum,
    Row0147Part10.hi_sum,
    Row0147Part11.hi_sum,
    Row0147Part12.hi_sum,
    Row0147Part13.hi_sum,
    Row0147Part14.hi_sum,
    Row0147Part15.hi_sum,
    Row0147Part16.hi_sum,
    Row0147Part17.hi_sum,
    Row0147Part18.hi_sum,
    Row0147Part19.hi_sum,
    Row0147Part20.hi_sum,
    Row0147Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (146 : Fin 1000) = true := by
  have hlo : (rowAt (146 : Fin 1000).val).lo = 0xe65483700314ca233d0547ab1389ef7dc1697e353f287daf56a1ea8214ac20b64d9b5fac9117f634cab61b352b05912d67b4c57791c95a52ad80065323af8a506c1582774a1070c244db51375844716e5dc4102affb27d4ba3e66cbae2af6b8dc41cda20556e645ed081283be6b3d05b4fb49656989d704e9d819f3a8bbbfa8374bdcd5b2eb5db4c7c6b6b1ce6786eebf2d6ad67fec5e8aa38e611a6e89b3ba1c0f3c79adc5e35dc80a8a67406dad2516749800a43bcc50034351d17d4b17cd914b81568ebbae708526e0934b3d19c7d4a6d1391d84c66a9de8c0c7c0aa948fe9596869af23d6dc51e1bf42ea234dbb7a486027d4aa4a1c63eda43edb21a43be1b9faa358bac871278656ac980c79d70037631efdb74780d88d1c265c5586999d491c11502a75e5fcba19528664d43bbf08fa4fb6524934fec19539aefbf96741d6ab34d1c61e1b72c466317266a671559180bd3f449cb8c65d433a35f59c8d92714abf37314e301d36f86fa3a1b2aca055b9635fca103345f40e864064a9d90d7e8aa4ed9e6360451216ac3bd1d1762e92f913aeb6fcebb5f6c0fe835652fdbedd73caf67d2a9a85aa210372d8bfb8eae := by decide +kernel
  have hden : bracketDen (focusAt (146 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe65483700314ca233d0547ab1389ef7dc1697e353f287daf56a1ea8214ac20b64d9b5fac9117f634cab61b352b05912d67b4c57791c95a52ad80065323af8a506c1582774a1070c244db51375844716e5dc4102affb27d4ba3e66cbae2af6b8dc41cda20556e645ed081283be6b3d05b4fb49656989d704e9d819f3a8bbbfa8374bdcd5b2eb5db4c7c6b6b1ce6786eebf2d6ad67fec5e8aa38e611a6e89b3ba1c0f3c79adc5e35dc80a8a67406dad2516749800a43bcc50034351d17d4b17cd914b81568ebbae708526e0934b3d19c7d4a6d1391d84c66a9de8c0c7c0aa948fe9596869af23d6dc51e1bf42ea234dbb7a486027d4aa4a1c63eda43edb21a43be1b9faa358bac871278656ac980c79d70037631efdb74780d88d1c265c5586999d491c11502a75e5fcba19528664d43bbf08fa4fb6524934fec19539aefbf96741d6ab34d1c61e1b72c466317266a671559180bd3f449cb8c65d433a35f59c8d92714abf37314e301d36f86fa3a1b2aca055b9635fca103345f40e864064a9d90d7e8aa4ed9e6360451216ac3bd1d1762e92f913aeb6fcebb5f6c0fe835652fdbedd73caf67d2a9a85aa210372d8bfb8eae : ℤ) + 5 = 0xe65483700314ca233d0547ab1389ef7dc1697e353f287daf56a1ea8214ac20b64d9b5fac9117f634cab61b352b05912d67b4c57791c95a52ad80065323af8a506c1582774a1070c244db51375844716e5dc4102affb27d4ba3e66cbae2af6b8dc41cda20556e645ed081283be6b3d05b4fb49656989d704e9d819f3a8bbbfa8374bdcd5b2eb5db4c7c6b6b1ce6786eebf2d6ad67fec5e8aa38e611a6e89b3ba1c0f3c79adc5e35dc80a8a67406dad2516749800a43bcc50034351d17d4b17cd914b81568ebbae708526e0934b3d19c7d4a6d1391d84c66a9de8c0c7c0aa948fe9596869af23d6dc51e1bf42ea234dbb7a486027d4aa4a1c63eda43edb21a43be1b9faa358bac871278656ac980c79d70037631efdb74780d88d1c265c5586999d491c11502a75e5fcba19528664d43bbf08fa4fb6524934fec19539aefbf96741d6ab34d1c61e1b72c466317266a671559180bd3f449cb8c65d433a35f59c8d92714abf37314e301d36f86fa3a1b2aca055b9635fca103345f40e864064a9d90d7e8aa4ed9e6360451216ac3bd1d1762e92f913aeb6fcebb5f6c0fe835652fdbedd73caf67d2a9a85aa210372d8bfb8eb3 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0147 :
    betaHardy (catalogLo (146 : Fin 1000)) * betaHardy (catalogHi (146 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
