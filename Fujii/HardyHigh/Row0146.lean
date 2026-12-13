import Fujii.HardyHigh.Row0146Part00
import Fujii.HardyHigh.Row0146Part01
import Fujii.HardyHigh.Row0146Part02
import Fujii.HardyHigh.Row0146Part03
import Fujii.HardyHigh.Row0146Part04
import Fujii.HardyHigh.Row0146Part05
import Fujii.HardyHigh.Row0146Part06
import Fujii.HardyHigh.Row0146Part07
import Fujii.HardyHigh.Row0146Part08
import Fujii.HardyHigh.Row0146Part09
import Fujii.HardyHigh.Row0146Part10
import Fujii.HardyHigh.Row0146Part11
import Fujii.HardyHigh.Row0146Part12
import Fujii.HardyHigh.Row0146Part13
import Fujii.HardyHigh.Row0146Part14
import Fujii.HardyHigh.Row0146Part15
import Fujii.HardyHigh.Row0146Part16
import Fujii.HardyHigh.Row0146Part17
import Fujii.HardyHigh.Row0146Part18
import Fujii.HardyHigh.Row0146Part19
import Fujii.HardyHigh.Row0146Part20
import Fujii.HardyHigh.Row0146Part21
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
  ⟨highNodesPart00, Row0146Part00.lo⟩,
  ⟨highNodesPart01, Row0146Part01.lo⟩,
  ⟨highNodesPart02, Row0146Part02.lo⟩,
  ⟨highNodesPart03, Row0146Part03.lo⟩,
  ⟨highNodesPart04, Row0146Part04.lo⟩,
  ⟨highNodesPart05, Row0146Part05.lo⟩,
  ⟨highNodesPart06, Row0146Part06.lo⟩,
  ⟨highNodesPart07, Row0146Part07.lo⟩,
  ⟨highNodesPart08, Row0146Part08.lo⟩,
  ⟨highNodesPart09, Row0146Part09.lo⟩,
  ⟨highNodesPart10, Row0146Part10.lo⟩,
  ⟨highNodesPart11, Row0146Part11.lo⟩,
  ⟨highNodesPart12, Row0146Part12.lo⟩,
  ⟨highNodesPart13, Row0146Part13.lo⟩,
  ⟨highNodesPart14, Row0146Part14.lo⟩,
  ⟨highNodesPart15, Row0146Part15.lo⟩,
  ⟨highNodesPart16, Row0146Part16.lo⟩,
  ⟨highNodesPart17, Row0146Part17.lo⟩,
  ⟨highNodesPart18, Row0146Part18.lo⟩,
  ⟨highNodesPart19, Row0146Part19.lo⟩,
  ⟨highNodesPart20, Row0146Part20.lo⟩,
  ⟨highNodesPart21, Row0146Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe4f58292a26e66fa9f148d556088ae0aa228d845625357364e92152eb1a2cc981f369c5d406dd1e99b834b970b9f65605818b241c7411772daf5e709a2a142288e96fc1f5007b9a3f102704ada141f8cb9fb7fd6d95208332a3a1fc307e83d1dba8ebc6713629537c8c6f298059de5a6be68b286a2ba2c75c56022a5f3b1aa24dc9b27651f1e30bc5bf1122e1d4ab7db94455b39d5dd805e48f3e810374ce30ec4b790e8c01421eb8c690ac5b959c714437ff5a670652443c9b156453d0fc6f3522d0fa284ed445dfcd50fcdd9440e9f2c7acbb870850384f5990b46de0fc1ff5cb0e43697115176ed23b1b0af3638ca23cacd19c80c4ce79dada3a22d7620be34fdd277c837d6dc4c51aa7680cfe9096301e9e1ee5714dfa0f32959da889db828980c37792eff1612056abc1cd52f453eee9a37ca3ee06ee4fb845fcbdd086b21cc2bdc494f01cc487ec37da3d0218374979c9890ef5e8915a1bc73718f912a4046e30647ffbc7a8d0133ddbc6435743af32286eb6a68b2a7fb7dbb45a1e8bd7c41dcd965c0d7ca23a41c37dab2717a4acae096a42199a408392b0acfc6e1415dc7d2da1533cb0ed4c8686f7c751f5f0f (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0146Part00.lo_sum,
    Row0146Part01.lo_sum,
    Row0146Part02.lo_sum,
    Row0146Part03.lo_sum,
    Row0146Part04.lo_sum,
    Row0146Part05.lo_sum,
    Row0146Part06.lo_sum,
    Row0146Part07.lo_sum,
    Row0146Part08.lo_sum,
    Row0146Part09.lo_sum,
    Row0146Part10.lo_sum,
    Row0146Part11.lo_sum,
    Row0146Part12.lo_sum,
    Row0146Part13.lo_sum,
    Row0146Part14.lo_sum,
    Row0146Part15.lo_sum,
    Row0146Part16.lo_sum,
    Row0146Part17.lo_sum,
    Row0146Part18.lo_sum,
    Row0146Part19.lo_sum,
    Row0146Part20.lo_sum,
    Row0146Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0146Part00.hi⟩,
  ⟨highNodesPart01, Row0146Part01.hi⟩,
  ⟨highNodesPart02, Row0146Part02.hi⟩,
  ⟨highNodesPart03, Row0146Part03.hi⟩,
  ⟨highNodesPart04, Row0146Part04.hi⟩,
  ⟨highNodesPart05, Row0146Part05.hi⟩,
  ⟨highNodesPart06, Row0146Part06.hi⟩,
  ⟨highNodesPart07, Row0146Part07.hi⟩,
  ⟨highNodesPart08, Row0146Part08.hi⟩,
  ⟨highNodesPart09, Row0146Part09.hi⟩,
  ⟨highNodesPart10, Row0146Part10.hi⟩,
  ⟨highNodesPart11, Row0146Part11.hi⟩,
  ⟨highNodesPart12, Row0146Part12.hi⟩,
  ⟨highNodesPart13, Row0146Part13.hi⟩,
  ⟨highNodesPart14, Row0146Part14.hi⟩,
  ⟨highNodesPart15, Row0146Part15.hi⟩,
  ⟨highNodesPart16, Row0146Part16.hi⟩,
  ⟨highNodesPart17, Row0146Part17.hi⟩,
  ⟨highNodesPart18, Row0146Part18.hi⟩,
  ⟨highNodesPart19, Row0146Part19.hi⟩,
  ⟨highNodesPart20, Row0146Part20.hi⟩,
  ⟨highNodesPart21, Row0146Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe4f58292a26e66fa9f148d556088ae0aa228d845625357364e92152eb1a2cc981f369c5d406dd1e99b834b970b9f65605818b241c7411772daf5e709a2a142288e96fc1f5007b9a3f102704ada141f8cb9fb7fd6d95208332a3a1fc307e83d1dba8ebc6713629537c8c6f298059de5a6be68b286a2ba2c75c56022a5f3b1aa24dc9b27651f1e30bc5bf1122e1d4ab7db94455b39d5dd805e48f3e810374ce30ec4b790e8c01421eb8c690ac5b959c714437ff5a670652443c9b156453d0fc6f3522d0fa284ed445dfcd50fcdd9440e9f2c7acbb870850384f5990b46de0fc1ff5cb0e43697115176ed23b1b0af3638ca23cacd19c80c4ce79dada3a22d7620be34fdd277c837d6dc4c51aa7680cfe9096301e9e1ee5714dfa0f32959da889db828980c37792eff1612056abc1cd52f453eee9a37ca3ee06ee4fb845fcbdd086b21cc2bdc494f01cc487ec37da3d0218374979c9890ef5e8915a1bc73718f912a4046e30647ffbc7a8d0133ddbc6435743af32286eb6a68b2a7fb7dbb45a1e8bd7c41dcd965c0d7ca23a41c37dab2717a4acae096a42199a408392b0acfc6e1415dc7d2da1533cb0ed4c8686f7c751f5f14 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0146Part00.hi_sum,
    Row0146Part01.hi_sum,
    Row0146Part02.hi_sum,
    Row0146Part03.hi_sum,
    Row0146Part04.hi_sum,
    Row0146Part05.hi_sum,
    Row0146Part06.hi_sum,
    Row0146Part07.hi_sum,
    Row0146Part08.hi_sum,
    Row0146Part09.hi_sum,
    Row0146Part10.hi_sum,
    Row0146Part11.hi_sum,
    Row0146Part12.hi_sum,
    Row0146Part13.hi_sum,
    Row0146Part14.hi_sum,
    Row0146Part15.hi_sum,
    Row0146Part16.hi_sum,
    Row0146Part17.hi_sum,
    Row0146Part18.hi_sum,
    Row0146Part19.hi_sum,
    Row0146Part20.hi_sum,
    Row0146Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (145 : Fin 1000) = true := by
  have hlo : (rowAt (145 : Fin 1000).val).lo = 0xe4f58292a26e66fa9f148d556088ae0aa228d845625357364e92152eb1a2cc981f369c5d406dd1e99b834b970b9f65605818b241c7411772daf5e709a2a142288e96fc1f5007b9a3f102704ada141f8cb9fb7fd6d95208332a3a1fc307e83d1dba8ebc6713629537c8c6f298059de5a6be68b286a2ba2c75c56022a5f3b1aa24dc9b27651f1e30bc5bf1122e1d4ab7db94455b39d5dd805e48f3e810374ce30ec4b790e8c01421eb8c690ac5b959c714437ff5a670652443c9b156453d0fc6f3522d0fa284ed445dfcd50fcdd9440e9f2c7acbb870850384f5990b46de0fc1ff5cb0e43697115176ed23b1b0af3638ca23cacd19c80c4ce79dada3a22d7620be34fdd277c837d6dc4c51aa7680cfe9096301e9e1ee5714dfa0f32959da889db828980c37792eff1612056abc1cd52f453eee9a37ca3ee06ee4fb845fcbdd086b21cc2bdc494f01cc487ec37da3d0218374979c9890ef5e8915a1bc73718f912a4046e30647ffbc7a8d0133ddbc6435743af32286eb6a68b2a7fb7dbb45a1e8bd7c41dcd965c0d7ca23a41c37dab2717a4acae096a42199a408392b0acfc6e1415dc7d2da1533cb0ed4c8686f7c751f5f0f := by decide +kernel
  have hden : bracketDen (focusAt (145 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe4f58292a26e66fa9f148d556088ae0aa228d845625357364e92152eb1a2cc981f369c5d406dd1e99b834b970b9f65605818b241c7411772daf5e709a2a142288e96fc1f5007b9a3f102704ada141f8cb9fb7fd6d95208332a3a1fc307e83d1dba8ebc6713629537c8c6f298059de5a6be68b286a2ba2c75c56022a5f3b1aa24dc9b27651f1e30bc5bf1122e1d4ab7db94455b39d5dd805e48f3e810374ce30ec4b790e8c01421eb8c690ac5b959c714437ff5a670652443c9b156453d0fc6f3522d0fa284ed445dfcd50fcdd9440e9f2c7acbb870850384f5990b46de0fc1ff5cb0e43697115176ed23b1b0af3638ca23cacd19c80c4ce79dada3a22d7620be34fdd277c837d6dc4c51aa7680cfe9096301e9e1ee5714dfa0f32959da889db828980c37792eff1612056abc1cd52f453eee9a37ca3ee06ee4fb845fcbdd086b21cc2bdc494f01cc487ec37da3d0218374979c9890ef5e8915a1bc73718f912a4046e30647ffbc7a8d0133ddbc6435743af32286eb6a68b2a7fb7dbb45a1e8bd7c41dcd965c0d7ca23a41c37dab2717a4acae096a42199a408392b0acfc6e1415dc7d2da1533cb0ed4c8686f7c751f5f0f : ℤ) + 5 = 0xe4f58292a26e66fa9f148d556088ae0aa228d845625357364e92152eb1a2cc981f369c5d406dd1e99b834b970b9f65605818b241c7411772daf5e709a2a142288e96fc1f5007b9a3f102704ada141f8cb9fb7fd6d95208332a3a1fc307e83d1dba8ebc6713629537c8c6f298059de5a6be68b286a2ba2c75c56022a5f3b1aa24dc9b27651f1e30bc5bf1122e1d4ab7db94455b39d5dd805e48f3e810374ce30ec4b790e8c01421eb8c690ac5b959c714437ff5a670652443c9b156453d0fc6f3522d0fa284ed445dfcd50fcdd9440e9f2c7acbb870850384f5990b46de0fc1ff5cb0e43697115176ed23b1b0af3638ca23cacd19c80c4ce79dada3a22d7620be34fdd277c837d6dc4c51aa7680cfe9096301e9e1ee5714dfa0f32959da889db828980c37792eff1612056abc1cd52f453eee9a37ca3ee06ee4fb845fcbdd086b21cc2bdc494f01cc487ec37da3d0218374979c9890ef5e8915a1bc73718f912a4046e30647ffbc7a8d0133ddbc6435743af32286eb6a68b2a7fb7dbb45a1e8bd7c41dcd965c0d7ca23a41c37dab2717a4acae096a42199a408392b0acfc6e1415dc7d2da1533cb0ed4c8686f7c751f5f14 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0146 :
    betaHardy (catalogLo (145 : Fin 1000)) * betaHardy (catalogHi (145 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
