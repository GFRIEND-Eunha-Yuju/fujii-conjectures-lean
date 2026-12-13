import Fujii.HardyHigh.Row0005Part00
import Fujii.HardyHigh.Row0005Part01
import Fujii.HardyHigh.Row0005Part02
import Fujii.HardyHigh.Row0005Part03
import Fujii.HardyHigh.Row0005Part04
import Fujii.HardyHigh.Row0005Part05
import Fujii.HardyHigh.Row0005Part06
import Fujii.HardyHigh.Row0005Part07
import Fujii.HardyHigh.Row0005Part08
import Fujii.HardyHigh.Row0005Part09
import Fujii.HardyHigh.Row0005Part10
import Fujii.HardyHigh.Row0005Part11
import Fujii.HardyHigh.Row0005Part12
import Fujii.HardyHigh.Row0005Part13
import Fujii.HardyHigh.Row0005Part14
import Fujii.HardyHigh.Row0005Part15
import Fujii.HardyHigh.Row0005Part16
import Fujii.HardyHigh.Row0005Part17
import Fujii.HardyHigh.Row0005Part18
import Fujii.HardyHigh.Row0005Part19
import Fujii.HardyHigh.Row0005Part20
import Fujii.HardyHigh.Row0005Part21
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
  ⟨highNodesPart00, Row0005Part00.lo⟩,
  ⟨highNodesPart01, Row0005Part01.lo⟩,
  ⟨highNodesPart02, Row0005Part02.lo⟩,
  ⟨highNodesPart03, Row0005Part03.lo⟩,
  ⟨highNodesPart04, Row0005Part04.lo⟩,
  ⟨highNodesPart05, Row0005Part05.lo⟩,
  ⟨highNodesPart06, Row0005Part06.lo⟩,
  ⟨highNodesPart07, Row0005Part07.lo⟩,
  ⟨highNodesPart08, Row0005Part08.lo⟩,
  ⟨highNodesPart09, Row0005Part09.lo⟩,
  ⟨highNodesPart10, Row0005Part10.lo⟩,
  ⟨highNodesPart11, Row0005Part11.lo⟩,
  ⟨highNodesPart12, Row0005Part12.lo⟩,
  ⟨highNodesPart13, Row0005Part13.lo⟩,
  ⟨highNodesPart14, Row0005Part14.lo⟩,
  ⟨highNodesPart15, Row0005Part15.lo⟩,
  ⟨highNodesPart16, Row0005Part16.lo⟩,
  ⟨highNodesPart17, Row0005Part17.lo⟩,
  ⟨highNodesPart18, Row0005Part18.lo⟩,
  ⟨highNodesPart19, Row0005Part19.lo⟩,
  ⟨highNodesPart20, Row0005Part20.lo⟩,
  ⟨highNodesPart21, Row0005Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x124ac010ec014dfa7e8f1d47f7061921c5f145b60ce4f163df58ca7479be3240ad98ccc12175835834ac6239ba2aef1692df6905a88300e7ed2600a8c1c4274bebf3631aa4b5b013ed84e59e9e67a2f48c6f502397915c2d6d360c6440f398e09b41a0356058d91cb647e453684b871ddb436b98acda729ed6c66dcf7caa4254a4b2a761a2b50f6e730f79124efaf5c579a923b9be0cf071968db479eed8467bac3f51a2ddb4caaef9a6904eb3885997a69c146854215cd202cc19156764630641b3ec25735b7cab02c6ba54cdd6b21ba22609853fee5e48db95587e01ed0316b008d7089cc3613389156078cd359e8ac3d3716d657b430c0c83bc07f05d858644736df0faccc5b9a2575a998dd5567c6542fe033478205156868cc71183e734865d213d097ca786b6cb1cbb41fde1f30a7a739a90ae39b95e0c39b573a4579a98171a85981f6be90ee95ee5ed83598487b23b60d7421989647b5a71d02bc76b2473a44f886b7b7a97c7db5577bad416bd511ffe7d46c9f6ba796063ff66d6e1cd36acd0917712e70fb42770cb37f5e3d6d8e165c14203ca9ab4a48a983bf083854723a646308698e842383c232d84241a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0005Part00.lo_sum,
    Row0005Part01.lo_sum,
    Row0005Part02.lo_sum,
    Row0005Part03.lo_sum,
    Row0005Part04.lo_sum,
    Row0005Part05.lo_sum,
    Row0005Part06.lo_sum,
    Row0005Part07.lo_sum,
    Row0005Part08.lo_sum,
    Row0005Part09.lo_sum,
    Row0005Part10.lo_sum,
    Row0005Part11.lo_sum,
    Row0005Part12.lo_sum,
    Row0005Part13.lo_sum,
    Row0005Part14.lo_sum,
    Row0005Part15.lo_sum,
    Row0005Part16.lo_sum,
    Row0005Part17.lo_sum,
    Row0005Part18.lo_sum,
    Row0005Part19.lo_sum,
    Row0005Part20.lo_sum,
    Row0005Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0005Part00.hi⟩,
  ⟨highNodesPart01, Row0005Part01.hi⟩,
  ⟨highNodesPart02, Row0005Part02.hi⟩,
  ⟨highNodesPart03, Row0005Part03.hi⟩,
  ⟨highNodesPart04, Row0005Part04.hi⟩,
  ⟨highNodesPart05, Row0005Part05.hi⟩,
  ⟨highNodesPart06, Row0005Part06.hi⟩,
  ⟨highNodesPart07, Row0005Part07.hi⟩,
  ⟨highNodesPart08, Row0005Part08.hi⟩,
  ⟨highNodesPart09, Row0005Part09.hi⟩,
  ⟨highNodesPart10, Row0005Part10.hi⟩,
  ⟨highNodesPart11, Row0005Part11.hi⟩,
  ⟨highNodesPart12, Row0005Part12.hi⟩,
  ⟨highNodesPart13, Row0005Part13.hi⟩,
  ⟨highNodesPart14, Row0005Part14.hi⟩,
  ⟨highNodesPart15, Row0005Part15.hi⟩,
  ⟨highNodesPart16, Row0005Part16.hi⟩,
  ⟨highNodesPart17, Row0005Part17.hi⟩,
  ⟨highNodesPart18, Row0005Part18.hi⟩,
  ⟨highNodesPart19, Row0005Part19.hi⟩,
  ⟨highNodesPart20, Row0005Part20.hi⟩,
  ⟨highNodesPart21, Row0005Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x124ac010ec014dfa7e8f1d47f7061921c5f145b60ce4f163df58ca7479be3240ad98ccc12175835834ac6239ba2aef1692df6905a88300e7ed2600a8c1c4274bebf3631aa4b5b013ed84e59e9e67a2f48c6f502397915c2d6d360c6440f398e09b41a0356058d91cb647e453684b871ddb436b98acda729ed6c66dcf7caa4254a4b2a761a2b50f6e730f79124efaf5c579a923b9be0cf071968db479eed8467bac3f51a2ddb4caaef9a6904eb3885997a69c146854215cd202cc19156764630641b3ec25735b7cab02c6ba54cdd6b21ba22609853fee5e48db95587e01ed0316b008d7089cc3613389156078cd359e8ac3d3716d657b430c0c83bc07f05d858644736df0faccc5b9a2575a998dd5567c6542fe033478205156868cc71183e734865d213d097ca786b6cb1cbb41fde1f30a7a739a90ae39b95e0c39b573a4579a98171a85981f6be90ee95ee5ed83598487b23b60d7421989647b5a71d02bc76b2473a44f886b7b7a97c7db5577bad416bd511ffe7d46c9f6ba796063ff66d6e1cd36acd0917712e70fb42770cb37f5e3d6d8e165c14203ca9ab4a48a983bf083854723a646308698e842383c232d84241f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0005Part00.hi_sum,
    Row0005Part01.hi_sum,
    Row0005Part02.hi_sum,
    Row0005Part03.hi_sum,
    Row0005Part04.hi_sum,
    Row0005Part05.hi_sum,
    Row0005Part06.hi_sum,
    Row0005Part07.hi_sum,
    Row0005Part08.hi_sum,
    Row0005Part09.hi_sum,
    Row0005Part10.hi_sum,
    Row0005Part11.hi_sum,
    Row0005Part12.hi_sum,
    Row0005Part13.hi_sum,
    Row0005Part14.hi_sum,
    Row0005Part15.hi_sum,
    Row0005Part16.hi_sum,
    Row0005Part17.hi_sum,
    Row0005Part18.hi_sum,
    Row0005Part19.hi_sum,
    Row0005Part20.hi_sum,
    Row0005Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (4 : Fin 1000) = true := by
  have hlo : (rowAt (4 : Fin 1000).val).lo = 0x124ac010ec014dfa7e8f1d47f7061921c5f145b60ce4f163df58ca7479be3240ad98ccc12175835834ac6239ba2aef1692df6905a88300e7ed2600a8c1c4274bebf3631aa4b5b013ed84e59e9e67a2f48c6f502397915c2d6d360c6440f398e09b41a0356058d91cb647e453684b871ddb436b98acda729ed6c66dcf7caa4254a4b2a761a2b50f6e730f79124efaf5c579a923b9be0cf071968db479eed8467bac3f51a2ddb4caaef9a6904eb3885997a69c146854215cd202cc19156764630641b3ec25735b7cab02c6ba54cdd6b21ba22609853fee5e48db95587e01ed0316b008d7089cc3613389156078cd359e8ac3d3716d657b430c0c83bc07f05d858644736df0faccc5b9a2575a998dd5567c6542fe033478205156868cc71183e734865d213d097ca786b6cb1cbb41fde1f30a7a739a90ae39b95e0c39b573a4579a98171a85981f6be90ee95ee5ed83598487b23b60d7421989647b5a71d02bc76b2473a44f886b7b7a97c7db5577bad416bd511ffe7d46c9f6ba796063ff66d6e1cd36acd0917712e70fb42770cb37f5e3d6d8e165c14203ca9ab4a48a983bf083854723a646308698e842383c232d84241a := by decide +kernel
  have hden : bracketDen (focusAt (4 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x124ac010ec014dfa7e8f1d47f7061921c5f145b60ce4f163df58ca7479be3240ad98ccc12175835834ac6239ba2aef1692df6905a88300e7ed2600a8c1c4274bebf3631aa4b5b013ed84e59e9e67a2f48c6f502397915c2d6d360c6440f398e09b41a0356058d91cb647e453684b871ddb436b98acda729ed6c66dcf7caa4254a4b2a761a2b50f6e730f79124efaf5c579a923b9be0cf071968db479eed8467bac3f51a2ddb4caaef9a6904eb3885997a69c146854215cd202cc19156764630641b3ec25735b7cab02c6ba54cdd6b21ba22609853fee5e48db95587e01ed0316b008d7089cc3613389156078cd359e8ac3d3716d657b430c0c83bc07f05d858644736df0faccc5b9a2575a998dd5567c6542fe033478205156868cc71183e734865d213d097ca786b6cb1cbb41fde1f30a7a739a90ae39b95e0c39b573a4579a98171a85981f6be90ee95ee5ed83598487b23b60d7421989647b5a71d02bc76b2473a44f886b7b7a97c7db5577bad416bd511ffe7d46c9f6ba796063ff66d6e1cd36acd0917712e70fb42770cb37f5e3d6d8e165c14203ca9ab4a48a983bf083854723a646308698e842383c232d84241a : ℤ) + 5 = 0x124ac010ec014dfa7e8f1d47f7061921c5f145b60ce4f163df58ca7479be3240ad98ccc12175835834ac6239ba2aef1692df6905a88300e7ed2600a8c1c4274bebf3631aa4b5b013ed84e59e9e67a2f48c6f502397915c2d6d360c6440f398e09b41a0356058d91cb647e453684b871ddb436b98acda729ed6c66dcf7caa4254a4b2a761a2b50f6e730f79124efaf5c579a923b9be0cf071968db479eed8467bac3f51a2ddb4caaef9a6904eb3885997a69c146854215cd202cc19156764630641b3ec25735b7cab02c6ba54cdd6b21ba22609853fee5e48db95587e01ed0316b008d7089cc3613389156078cd359e8ac3d3716d657b430c0c83bc07f05d858644736df0faccc5b9a2575a998dd5567c6542fe033478205156868cc71183e734865d213d097ca786b6cb1cbb41fde1f30a7a739a90ae39b95e0c39b573a4579a98171a85981f6be90ee95ee5ed83598487b23b60d7421989647b5a71d02bc76b2473a44f886b7b7a97c7db5577bad416bd511ffe7d46c9f6ba796063ff66d6e1cd36acd0917712e70fb42770cb37f5e3d6d8e165c14203ca9ab4a48a983bf083854723a646308698e842383c232d84241f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0005 :
    betaHardy (catalogLo (4 : Fin 1000)) * betaHardy (catalogHi (4 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
