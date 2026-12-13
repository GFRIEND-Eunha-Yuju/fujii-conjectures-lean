import Fujii.HardyHigh.Row0044Part00
import Fujii.HardyHigh.Row0044Part01
import Fujii.HardyHigh.Row0044Part02
import Fujii.HardyHigh.Row0044Part03
import Fujii.HardyHigh.Row0044Part04
import Fujii.HardyHigh.Row0044Part05
import Fujii.HardyHigh.Row0044Part06
import Fujii.HardyHigh.Row0044Part07
import Fujii.HardyHigh.Row0044Part08
import Fujii.HardyHigh.Row0044Part09
import Fujii.HardyHigh.Row0044Part10
import Fujii.HardyHigh.Row0044Part11
import Fujii.HardyHigh.Row0044Part12
import Fujii.HardyHigh.Row0044Part13
import Fujii.HardyHigh.Row0044Part14
import Fujii.HardyHigh.Row0044Part15
import Fujii.HardyHigh.Row0044Part16
import Fujii.HardyHigh.Row0044Part17
import Fujii.HardyHigh.Row0044Part18
import Fujii.HardyHigh.Row0044Part19
import Fujii.HardyHigh.Row0044Part20
import Fujii.HardyHigh.Row0044Part21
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
  ⟨highNodesPart00, Row0044Part00.lo⟩,
  ⟨highNodesPart01, Row0044Part01.lo⟩,
  ⟨highNodesPart02, Row0044Part02.lo⟩,
  ⟨highNodesPart03, Row0044Part03.lo⟩,
  ⟨highNodesPart04, Row0044Part04.lo⟩,
  ⟨highNodesPart05, Row0044Part05.lo⟩,
  ⟨highNodesPart06, Row0044Part06.lo⟩,
  ⟨highNodesPart07, Row0044Part07.lo⟩,
  ⟨highNodesPart08, Row0044Part08.lo⟩,
  ⟨highNodesPart09, Row0044Part09.lo⟩,
  ⟨highNodesPart10, Row0044Part10.lo⟩,
  ⟨highNodesPart11, Row0044Part11.lo⟩,
  ⟨highNodesPart12, Row0044Part12.lo⟩,
  ⟨highNodesPart13, Row0044Part13.lo⟩,
  ⟨highNodesPart14, Row0044Part14.lo⟩,
  ⟨highNodesPart15, Row0044Part15.lo⟩,
  ⟨highNodesPart16, Row0044Part16.lo⟩,
  ⟨highNodesPart17, Row0044Part17.lo⟩,
  ⟨highNodesPart18, Row0044Part18.lo⟩,
  ⟨highNodesPart19, Row0044Part19.lo⟩,
  ⟨highNodesPart20, Row0044Part20.lo⟩,
  ⟨highNodesPart21, Row0044Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x59cd16f62d8007aeb681ddc20ff895b9d48a81c4079b4ad4226740f51426c5cade78e06f3cc3a5043ad04edf3b23651e8327095e08a9818a311a8c885c794334fffc70752525e9050d8b43cdb40669bb8ac54be81dd45f434731094cd2df34aa4f76dea4057644ddb3061819385a25e876626c29deea71fa94a4bec89cdd2416fd4aad590a107d7e6eb265f6360da453d59c4264699e61527b6493d1ecd82cce58e914d04a3155fdc6408fc8dd77aacfc8329bdca5c93392d594bbd236871cd1a0ec3c521fcdb8f5950dfa10c3a409ce6c2adf68f6708ada54b897695871e2890bc5eb98fb019964640559bd373701909b9534d62738d55d18c84c5b183c27da354de20d69a1e7b6cae7cf033c2458ce392fcb8b1eb9693abbdfe88cb0dd3af67fcbf4074cfa4f56e932b203b2ede356d04a9625500495ed0b4e3a7064cf7db0b352b5da35c856cea2c386eb453c691ba37c5ce8854c455d8115e0397e0789da4529c94fd45b84cc1e25dce33aeded790b12dc6e725300bcbadcc6f3186aba4575243191069042eaaccf418f57a5b95a5a0d60437359088ac28ab79dd9e6466477dac2e1447c2213dfd0924a1ec6f3bdec (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0044Part00.lo_sum,
    Row0044Part01.lo_sum,
    Row0044Part02.lo_sum,
    Row0044Part03.lo_sum,
    Row0044Part04.lo_sum,
    Row0044Part05.lo_sum,
    Row0044Part06.lo_sum,
    Row0044Part07.lo_sum,
    Row0044Part08.lo_sum,
    Row0044Part09.lo_sum,
    Row0044Part10.lo_sum,
    Row0044Part11.lo_sum,
    Row0044Part12.lo_sum,
    Row0044Part13.lo_sum,
    Row0044Part14.lo_sum,
    Row0044Part15.lo_sum,
    Row0044Part16.lo_sum,
    Row0044Part17.lo_sum,
    Row0044Part18.lo_sum,
    Row0044Part19.lo_sum,
    Row0044Part20.lo_sum,
    Row0044Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0044Part00.hi⟩,
  ⟨highNodesPart01, Row0044Part01.hi⟩,
  ⟨highNodesPart02, Row0044Part02.hi⟩,
  ⟨highNodesPart03, Row0044Part03.hi⟩,
  ⟨highNodesPart04, Row0044Part04.hi⟩,
  ⟨highNodesPart05, Row0044Part05.hi⟩,
  ⟨highNodesPart06, Row0044Part06.hi⟩,
  ⟨highNodesPart07, Row0044Part07.hi⟩,
  ⟨highNodesPart08, Row0044Part08.hi⟩,
  ⟨highNodesPart09, Row0044Part09.hi⟩,
  ⟨highNodesPart10, Row0044Part10.hi⟩,
  ⟨highNodesPart11, Row0044Part11.hi⟩,
  ⟨highNodesPart12, Row0044Part12.hi⟩,
  ⟨highNodesPart13, Row0044Part13.hi⟩,
  ⟨highNodesPart14, Row0044Part14.hi⟩,
  ⟨highNodesPart15, Row0044Part15.hi⟩,
  ⟨highNodesPart16, Row0044Part16.hi⟩,
  ⟨highNodesPart17, Row0044Part17.hi⟩,
  ⟨highNodesPart18, Row0044Part18.hi⟩,
  ⟨highNodesPart19, Row0044Part19.hi⟩,
  ⟨highNodesPart20, Row0044Part20.hi⟩,
  ⟨highNodesPart21, Row0044Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x59cd16f62d8007aeb681ddc20ff895b9d48a81c4079b4ad4226740f51426c5cade78e06f3cc3a5043ad04edf3b23651e8327095e08a9818a311a8c885c794334fffc70752525e9050d8b43cdb40669bb8ac54be81dd45f434731094cd2df34aa4f76dea4057644ddb3061819385a25e876626c29deea71fa94a4bec89cdd2416fd4aad590a107d7e6eb265f6360da453d59c4264699e61527b6493d1ecd82cce58e914d04a3155fdc6408fc8dd77aacfc8329bdca5c93392d594bbd236871cd1a0ec3c521fcdb8f5950dfa10c3a409ce6c2adf68f6708ada54b897695871e2890bc5eb98fb019964640559bd373701909b9534d62738d55d18c84c5b183c27da354de20d69a1e7b6cae7cf033c2458ce392fcb8b1eb9693abbdfe88cb0dd3af67fcbf4074cfa4f56e932b203b2ede356d04a9625500495ed0b4e3a7064cf7db0b352b5da35c856cea2c386eb453c691ba37c5ce8854c455d8115e0397e0789da4529c94fd45b84cc1e25dce33aeded790b12dc6e725300bcbadcc6f3186aba4575243191069042eaaccf418f57a5b95a5a0d60437359088ac28ab79dd9e6466477dac2e1447c2213dfd0924a1ec6f3bdf1 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0044Part00.hi_sum,
    Row0044Part01.hi_sum,
    Row0044Part02.hi_sum,
    Row0044Part03.hi_sum,
    Row0044Part04.hi_sum,
    Row0044Part05.hi_sum,
    Row0044Part06.hi_sum,
    Row0044Part07.hi_sum,
    Row0044Part08.hi_sum,
    Row0044Part09.hi_sum,
    Row0044Part10.hi_sum,
    Row0044Part11.hi_sum,
    Row0044Part12.hi_sum,
    Row0044Part13.hi_sum,
    Row0044Part14.hi_sum,
    Row0044Part15.hi_sum,
    Row0044Part16.hi_sum,
    Row0044Part17.hi_sum,
    Row0044Part18.hi_sum,
    Row0044Part19.hi_sum,
    Row0044Part20.hi_sum,
    Row0044Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (43 : Fin 1000) = true := by
  have hlo : (rowAt (43 : Fin 1000).val).lo = 0x59cd16f62d8007aeb681ddc20ff895b9d48a81c4079b4ad4226740f51426c5cade78e06f3cc3a5043ad04edf3b23651e8327095e08a9818a311a8c885c794334fffc70752525e9050d8b43cdb40669bb8ac54be81dd45f434731094cd2df34aa4f76dea4057644ddb3061819385a25e876626c29deea71fa94a4bec89cdd2416fd4aad590a107d7e6eb265f6360da453d59c4264699e61527b6493d1ecd82cce58e914d04a3155fdc6408fc8dd77aacfc8329bdca5c93392d594bbd236871cd1a0ec3c521fcdb8f5950dfa10c3a409ce6c2adf68f6708ada54b897695871e2890bc5eb98fb019964640559bd373701909b9534d62738d55d18c84c5b183c27da354de20d69a1e7b6cae7cf033c2458ce392fcb8b1eb9693abbdfe88cb0dd3af67fcbf4074cfa4f56e932b203b2ede356d04a9625500495ed0b4e3a7064cf7db0b352b5da35c856cea2c386eb453c691ba37c5ce8854c455d8115e0397e0789da4529c94fd45b84cc1e25dce33aeded790b12dc6e725300bcbadcc6f3186aba4575243191069042eaaccf418f57a5b95a5a0d60437359088ac28ab79dd9e6466477dac2e1447c2213dfd0924a1ec6f3bdec := by decide +kernel
  have hden : bracketDen (focusAt (43 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x59cd16f62d8007aeb681ddc20ff895b9d48a81c4079b4ad4226740f51426c5cade78e06f3cc3a5043ad04edf3b23651e8327095e08a9818a311a8c885c794334fffc70752525e9050d8b43cdb40669bb8ac54be81dd45f434731094cd2df34aa4f76dea4057644ddb3061819385a25e876626c29deea71fa94a4bec89cdd2416fd4aad590a107d7e6eb265f6360da453d59c4264699e61527b6493d1ecd82cce58e914d04a3155fdc6408fc8dd77aacfc8329bdca5c93392d594bbd236871cd1a0ec3c521fcdb8f5950dfa10c3a409ce6c2adf68f6708ada54b897695871e2890bc5eb98fb019964640559bd373701909b9534d62738d55d18c84c5b183c27da354de20d69a1e7b6cae7cf033c2458ce392fcb8b1eb9693abbdfe88cb0dd3af67fcbf4074cfa4f56e932b203b2ede356d04a9625500495ed0b4e3a7064cf7db0b352b5da35c856cea2c386eb453c691ba37c5ce8854c455d8115e0397e0789da4529c94fd45b84cc1e25dce33aeded790b12dc6e725300bcbadcc6f3186aba4575243191069042eaaccf418f57a5b95a5a0d60437359088ac28ab79dd9e6466477dac2e1447c2213dfd0924a1ec6f3bdec : ℤ) + 5 = 0x59cd16f62d8007aeb681ddc20ff895b9d48a81c4079b4ad4226740f51426c5cade78e06f3cc3a5043ad04edf3b23651e8327095e08a9818a311a8c885c794334fffc70752525e9050d8b43cdb40669bb8ac54be81dd45f434731094cd2df34aa4f76dea4057644ddb3061819385a25e876626c29deea71fa94a4bec89cdd2416fd4aad590a107d7e6eb265f6360da453d59c4264699e61527b6493d1ecd82cce58e914d04a3155fdc6408fc8dd77aacfc8329bdca5c93392d594bbd236871cd1a0ec3c521fcdb8f5950dfa10c3a409ce6c2adf68f6708ada54b897695871e2890bc5eb98fb019964640559bd373701909b9534d62738d55d18c84c5b183c27da354de20d69a1e7b6cae7cf033c2458ce392fcb8b1eb9693abbdfe88cb0dd3af67fcbf4074cfa4f56e932b203b2ede356d04a9625500495ed0b4e3a7064cf7db0b352b5da35c856cea2c386eb453c691ba37c5ce8854c455d8115e0397e0789da4529c94fd45b84cc1e25dce33aeded790b12dc6e725300bcbadcc6f3186aba4575243191069042eaaccf418f57a5b95a5a0d60437359088ac28ab79dd9e6466477dac2e1447c2213dfd0924a1ec6f3bdf1 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0044 :
    betaHardy (catalogLo (43 : Fin 1000)) * betaHardy (catalogHi (43 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
