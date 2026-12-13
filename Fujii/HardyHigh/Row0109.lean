import Fujii.HardyHigh.Row0109Part00
import Fujii.HardyHigh.Row0109Part01
import Fujii.HardyHigh.Row0109Part02
import Fujii.HardyHigh.Row0109Part03
import Fujii.HardyHigh.Row0109Part04
import Fujii.HardyHigh.Row0109Part05
import Fujii.HardyHigh.Row0109Part06
import Fujii.HardyHigh.Row0109Part07
import Fujii.HardyHigh.Row0109Part08
import Fujii.HardyHigh.Row0109Part09
import Fujii.HardyHigh.Row0109Part10
import Fujii.HardyHigh.Row0109Part11
import Fujii.HardyHigh.Row0109Part12
import Fujii.HardyHigh.Row0109Part13
import Fujii.HardyHigh.Row0109Part14
import Fujii.HardyHigh.Row0109Part15
import Fujii.HardyHigh.Row0109Part16
import Fujii.HardyHigh.Row0109Part17
import Fujii.HardyHigh.Row0109Part18
import Fujii.HardyHigh.Row0109Part19
import Fujii.HardyHigh.Row0109Part20
import Fujii.HardyHigh.Row0109Part21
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
  ⟨highNodesPart00, Row0109Part00.lo⟩,
  ⟨highNodesPart01, Row0109Part01.lo⟩,
  ⟨highNodesPart02, Row0109Part02.lo⟩,
  ⟨highNodesPart03, Row0109Part03.lo⟩,
  ⟨highNodesPart04, Row0109Part04.lo⟩,
  ⟨highNodesPart05, Row0109Part05.lo⟩,
  ⟨highNodesPart06, Row0109Part06.lo⟩,
  ⟨highNodesPart07, Row0109Part07.lo⟩,
  ⟨highNodesPart08, Row0109Part08.lo⟩,
  ⟨highNodesPart09, Row0109Part09.lo⟩,
  ⟨highNodesPart10, Row0109Part10.lo⟩,
  ⟨highNodesPart11, Row0109Part11.lo⟩,
  ⟨highNodesPart12, Row0109Part12.lo⟩,
  ⟨highNodesPart13, Row0109Part13.lo⟩,
  ⟨highNodesPart14, Row0109Part14.lo⟩,
  ⟨highNodesPart15, Row0109Part15.lo⟩,
  ⟨highNodesPart16, Row0109Part16.lo⟩,
  ⟨highNodesPart17, Row0109Part17.lo⟩,
  ⟨highNodesPart18, Row0109Part18.lo⟩,
  ⟨highNodesPart19, Row0109Part19.lo⟩,
  ⟨highNodesPart20, Row0109Part20.lo⟩,
  ⟨highNodesPart21, Row0109Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb59d6afc7f881bbdec6dcfdeafb32bbeedbfa5b29bb182d3c99362df345f473036421cfd1fb7e5ca1ec835c1d527e11aba6a629e964ec8090e40b77b59507e061cc142180607f6a40efa52a934c85ba24d8f940501d9158bb8a209de7e33cbaa61e8a27a7abdeae4e5a7f0520e3ab1ec382afb9e7622d623300452b08be56dab3fbb9dd7801b40155d141f3d5ddebdeeade00d0b289321ac327a61bd6b8606720703188b0412bb479be27a6c0a507c01cb7d0a047d434d6604186d92a54c24fbc74aedde9e3ffd77b02e070d65b8d276b66db26bfed18ffcc317871024c3c156baa7d52a1f59e54fd8b547c06e9eda5764f0a9bdada0d98ff67816dcfbe0915215c2f69f7db0a71fe95881d656bb3d0c835b9cdce91fef4c9f9946a46570066d962d730277bb680ec22ac5e46a0e9a8b6b6ba7221eb76c7492f353e95fedc4ef381947a3f299875002ac793dfe66daaae0780f6c1943e1ec698e8b9e97510d727b4620d4b82aa115de341f91527f8e376c87886c08ff58a45d19568a3aca28b425ca2d463ee7e3dd4151555860d564561a5815bd3a863e8a90a3a00b54cca205342a85b6dbf192a46d8eec4ceebe5cb41d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0109Part00.lo_sum,
    Row0109Part01.lo_sum,
    Row0109Part02.lo_sum,
    Row0109Part03.lo_sum,
    Row0109Part04.lo_sum,
    Row0109Part05.lo_sum,
    Row0109Part06.lo_sum,
    Row0109Part07.lo_sum,
    Row0109Part08.lo_sum,
    Row0109Part09.lo_sum,
    Row0109Part10.lo_sum,
    Row0109Part11.lo_sum,
    Row0109Part12.lo_sum,
    Row0109Part13.lo_sum,
    Row0109Part14.lo_sum,
    Row0109Part15.lo_sum,
    Row0109Part16.lo_sum,
    Row0109Part17.lo_sum,
    Row0109Part18.lo_sum,
    Row0109Part19.lo_sum,
    Row0109Part20.lo_sum,
    Row0109Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0109Part00.hi⟩,
  ⟨highNodesPart01, Row0109Part01.hi⟩,
  ⟨highNodesPart02, Row0109Part02.hi⟩,
  ⟨highNodesPart03, Row0109Part03.hi⟩,
  ⟨highNodesPart04, Row0109Part04.hi⟩,
  ⟨highNodesPart05, Row0109Part05.hi⟩,
  ⟨highNodesPart06, Row0109Part06.hi⟩,
  ⟨highNodesPart07, Row0109Part07.hi⟩,
  ⟨highNodesPart08, Row0109Part08.hi⟩,
  ⟨highNodesPart09, Row0109Part09.hi⟩,
  ⟨highNodesPart10, Row0109Part10.hi⟩,
  ⟨highNodesPart11, Row0109Part11.hi⟩,
  ⟨highNodesPart12, Row0109Part12.hi⟩,
  ⟨highNodesPart13, Row0109Part13.hi⟩,
  ⟨highNodesPart14, Row0109Part14.hi⟩,
  ⟨highNodesPart15, Row0109Part15.hi⟩,
  ⟨highNodesPart16, Row0109Part16.hi⟩,
  ⟨highNodesPart17, Row0109Part17.hi⟩,
  ⟨highNodesPart18, Row0109Part18.hi⟩,
  ⟨highNodesPart19, Row0109Part19.hi⟩,
  ⟨highNodesPart20, Row0109Part20.hi⟩,
  ⟨highNodesPart21, Row0109Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb59d6afc7f881bbdec6dcfdeafb32bbeedbfa5b29bb182d3c99362df345f473036421cfd1fb7e5ca1ec835c1d527e11aba6a629e964ec8090e40b77b59507e061cc142180607f6a40efa52a934c85ba24d8f940501d9158bb8a209de7e33cbaa61e8a27a7abdeae4e5a7f0520e3ab1ec382afb9e7622d623300452b08be56dab3fbb9dd7801b40155d141f3d5ddebdeeade00d0b289321ac327a61bd6b8606720703188b0412bb479be27a6c0a507c01cb7d0a047d434d6604186d92a54c24fbc74aedde9e3ffd77b02e070d65b8d276b66db26bfed18ffcc317871024c3c156baa7d52a1f59e54fd8b547c06e9eda5764f0a9bdada0d98ff67816dcfbe0915215c2f69f7db0a71fe95881d656bb3d0c835b9cdce91fef4c9f9946a46570066d962d730277bb680ec22ac5e46a0e9a8b6b6ba7221eb76c7492f353e95fedc4ef381947a3f299875002ac793dfe66daaae0780f6c1943e1ec698e8b9e97510d727b4620d4b82aa115de341f91527f8e376c87886c08ff58a45d19568a3aca28b425ca2d463ee7e3dd4151555860d564561a5815bd3a863e8a90a3a00b54cca205342a85b6dbf192a46d8eec4ceebe5cb422 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0109Part00.hi_sum,
    Row0109Part01.hi_sum,
    Row0109Part02.hi_sum,
    Row0109Part03.hi_sum,
    Row0109Part04.hi_sum,
    Row0109Part05.hi_sum,
    Row0109Part06.hi_sum,
    Row0109Part07.hi_sum,
    Row0109Part08.hi_sum,
    Row0109Part09.hi_sum,
    Row0109Part10.hi_sum,
    Row0109Part11.hi_sum,
    Row0109Part12.hi_sum,
    Row0109Part13.hi_sum,
    Row0109Part14.hi_sum,
    Row0109Part15.hi_sum,
    Row0109Part16.hi_sum,
    Row0109Part17.hi_sum,
    Row0109Part18.hi_sum,
    Row0109Part19.hi_sum,
    Row0109Part20.hi_sum,
    Row0109Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (108 : Fin 1000) = true := by
  have hlo : (rowAt (108 : Fin 1000).val).lo = 0xb59d6afc7f881bbdec6dcfdeafb32bbeedbfa5b29bb182d3c99362df345f473036421cfd1fb7e5ca1ec835c1d527e11aba6a629e964ec8090e40b77b59507e061cc142180607f6a40efa52a934c85ba24d8f940501d9158bb8a209de7e33cbaa61e8a27a7abdeae4e5a7f0520e3ab1ec382afb9e7622d623300452b08be56dab3fbb9dd7801b40155d141f3d5ddebdeeade00d0b289321ac327a61bd6b8606720703188b0412bb479be27a6c0a507c01cb7d0a047d434d6604186d92a54c24fbc74aedde9e3ffd77b02e070d65b8d276b66db26bfed18ffcc317871024c3c156baa7d52a1f59e54fd8b547c06e9eda5764f0a9bdada0d98ff67816dcfbe0915215c2f69f7db0a71fe95881d656bb3d0c835b9cdce91fef4c9f9946a46570066d962d730277bb680ec22ac5e46a0e9a8b6b6ba7221eb76c7492f353e95fedc4ef381947a3f299875002ac793dfe66daaae0780f6c1943e1ec698e8b9e97510d727b4620d4b82aa115de341f91527f8e376c87886c08ff58a45d19568a3aca28b425ca2d463ee7e3dd4151555860d564561a5815bd3a863e8a90a3a00b54cca205342a85b6dbf192a46d8eec4ceebe5cb41d := by decide +kernel
  have hden : bracketDen (focusAt (108 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb59d6afc7f881bbdec6dcfdeafb32bbeedbfa5b29bb182d3c99362df345f473036421cfd1fb7e5ca1ec835c1d527e11aba6a629e964ec8090e40b77b59507e061cc142180607f6a40efa52a934c85ba24d8f940501d9158bb8a209de7e33cbaa61e8a27a7abdeae4e5a7f0520e3ab1ec382afb9e7622d623300452b08be56dab3fbb9dd7801b40155d141f3d5ddebdeeade00d0b289321ac327a61bd6b8606720703188b0412bb479be27a6c0a507c01cb7d0a047d434d6604186d92a54c24fbc74aedde9e3ffd77b02e070d65b8d276b66db26bfed18ffcc317871024c3c156baa7d52a1f59e54fd8b547c06e9eda5764f0a9bdada0d98ff67816dcfbe0915215c2f69f7db0a71fe95881d656bb3d0c835b9cdce91fef4c9f9946a46570066d962d730277bb680ec22ac5e46a0e9a8b6b6ba7221eb76c7492f353e95fedc4ef381947a3f299875002ac793dfe66daaae0780f6c1943e1ec698e8b9e97510d727b4620d4b82aa115de341f91527f8e376c87886c08ff58a45d19568a3aca28b425ca2d463ee7e3dd4151555860d564561a5815bd3a863e8a90a3a00b54cca205342a85b6dbf192a46d8eec4ceebe5cb41d : ℤ) + 5 = 0xb59d6afc7f881bbdec6dcfdeafb32bbeedbfa5b29bb182d3c99362df345f473036421cfd1fb7e5ca1ec835c1d527e11aba6a629e964ec8090e40b77b59507e061cc142180607f6a40efa52a934c85ba24d8f940501d9158bb8a209de7e33cbaa61e8a27a7abdeae4e5a7f0520e3ab1ec382afb9e7622d623300452b08be56dab3fbb9dd7801b40155d141f3d5ddebdeeade00d0b289321ac327a61bd6b8606720703188b0412bb479be27a6c0a507c01cb7d0a047d434d6604186d92a54c24fbc74aedde9e3ffd77b02e070d65b8d276b66db26bfed18ffcc317871024c3c156baa7d52a1f59e54fd8b547c06e9eda5764f0a9bdada0d98ff67816dcfbe0915215c2f69f7db0a71fe95881d656bb3d0c835b9cdce91fef4c9f9946a46570066d962d730277bb680ec22ac5e46a0e9a8b6b6ba7221eb76c7492f353e95fedc4ef381947a3f299875002ac793dfe66daaae0780f6c1943e1ec698e8b9e97510d727b4620d4b82aa115de341f91527f8e376c87886c08ff58a45d19568a3aca28b425ca2d463ee7e3dd4151555860d564561a5815bd3a863e8a90a3a00b54cca205342a85b6dbf192a46d8eec4ceebe5cb422 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0109 :
    betaHardy (catalogLo (108 : Fin 1000)) * betaHardy (catalogHi (108 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
