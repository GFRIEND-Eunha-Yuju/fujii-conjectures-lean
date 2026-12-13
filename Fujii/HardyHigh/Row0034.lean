import Fujii.HardyHigh.Row0034Part00
import Fujii.HardyHigh.Row0034Part01
import Fujii.HardyHigh.Row0034Part02
import Fujii.HardyHigh.Row0034Part03
import Fujii.HardyHigh.Row0034Part04
import Fujii.HardyHigh.Row0034Part05
import Fujii.HardyHigh.Row0034Part06
import Fujii.HardyHigh.Row0034Part07
import Fujii.HardyHigh.Row0034Part08
import Fujii.HardyHigh.Row0034Part09
import Fujii.HardyHigh.Row0034Part10
import Fujii.HardyHigh.Row0034Part11
import Fujii.HardyHigh.Row0034Part12
import Fujii.HardyHigh.Row0034Part13
import Fujii.HardyHigh.Row0034Part14
import Fujii.HardyHigh.Row0034Part15
import Fujii.HardyHigh.Row0034Part16
import Fujii.HardyHigh.Row0034Part17
import Fujii.HardyHigh.Row0034Part18
import Fujii.HardyHigh.Row0034Part19
import Fujii.HardyHigh.Row0034Part20
import Fujii.HardyHigh.Row0034Part21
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
  ⟨highNodesPart00, Row0034Part00.lo⟩,
  ⟨highNodesPart01, Row0034Part01.lo⟩,
  ⟨highNodesPart02, Row0034Part02.lo⟩,
  ⟨highNodesPart03, Row0034Part03.lo⟩,
  ⟨highNodesPart04, Row0034Part04.lo⟩,
  ⟨highNodesPart05, Row0034Part05.lo⟩,
  ⟨highNodesPart06, Row0034Part06.lo⟩,
  ⟨highNodesPart07, Row0034Part07.lo⟩,
  ⟨highNodesPart08, Row0034Part08.lo⟩,
  ⟨highNodesPart09, Row0034Part09.lo⟩,
  ⟨highNodesPart10, Row0034Part10.lo⟩,
  ⟨highNodesPart11, Row0034Part11.lo⟩,
  ⟨highNodesPart12, Row0034Part12.lo⟩,
  ⟨highNodesPart13, Row0034Part13.lo⟩,
  ⟨highNodesPart14, Row0034Part14.lo⟩,
  ⟨highNodesPart15, Row0034Part15.lo⟩,
  ⟨highNodesPart16, Row0034Part16.lo⟩,
  ⟨highNodesPart17, Row0034Part17.lo⟩,
  ⟨highNodesPart18, Row0034Part18.lo⟩,
  ⟨highNodesPart19, Row0034Part19.lo⟩,
  ⟨highNodesPart20, Row0034Part20.lo⟩,
  ⟨highNodesPart21, Row0034Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x49c483c2f407a219ac97016669a3ea389e938367fcbd188f10a40cb088d0c19b1bf9a13b48d3a23c35cd2367cbf1f70c66419c86c5ec63daeb754ff5c6bc086864251080a7b8fa263ab530a139440566ad021997291e704a9a7282a3145d87f323fbc3f1432e4efb6fd73b36f44e0d5d11325ec249011724aa1000666f6851a337b96c965ea851c6f0adf6a9088c5e42c8d580c3e49b15ba04e55a179de7c25ffd8439d29ddfb35187a66845e4ee9b7fac5c3d43e796f4b6d78e156ba6203c2b183f978a8fac2e5c21f4795736c94126db9c7d8f1c31cb737434605b02961c7790fdd44320725cd2651d0264ecb88a2df1a63760f98d4c878ed39f9839ca12d1b5bdbedaafb9d6366818e37c95f6f13dc3c723c649b2181ec5a5ecb773b8d9e88922bd70c8aea17118a9525f7abe66b2f6685603b5177bada0445893d06e7a46e42423cc0b3c06c862a298afc29d6d20752a58e4a309c453cc6018c52e0ed3338bc81bd6188513d59d3d206ec4c9b13cc5cbfb664c3fbd467a7df5f0f98ff9b3bdb31e80a8b5ca84958b5cf02d833133c7e659efdff956a2ec66764a813aff028c1f934d00655a832588fa7451e85fb6d6 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0034Part00.lo_sum,
    Row0034Part01.lo_sum,
    Row0034Part02.lo_sum,
    Row0034Part03.lo_sum,
    Row0034Part04.lo_sum,
    Row0034Part05.lo_sum,
    Row0034Part06.lo_sum,
    Row0034Part07.lo_sum,
    Row0034Part08.lo_sum,
    Row0034Part09.lo_sum,
    Row0034Part10.lo_sum,
    Row0034Part11.lo_sum,
    Row0034Part12.lo_sum,
    Row0034Part13.lo_sum,
    Row0034Part14.lo_sum,
    Row0034Part15.lo_sum,
    Row0034Part16.lo_sum,
    Row0034Part17.lo_sum,
    Row0034Part18.lo_sum,
    Row0034Part19.lo_sum,
    Row0034Part20.lo_sum,
    Row0034Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0034Part00.hi⟩,
  ⟨highNodesPart01, Row0034Part01.hi⟩,
  ⟨highNodesPart02, Row0034Part02.hi⟩,
  ⟨highNodesPart03, Row0034Part03.hi⟩,
  ⟨highNodesPart04, Row0034Part04.hi⟩,
  ⟨highNodesPart05, Row0034Part05.hi⟩,
  ⟨highNodesPart06, Row0034Part06.hi⟩,
  ⟨highNodesPart07, Row0034Part07.hi⟩,
  ⟨highNodesPart08, Row0034Part08.hi⟩,
  ⟨highNodesPart09, Row0034Part09.hi⟩,
  ⟨highNodesPart10, Row0034Part10.hi⟩,
  ⟨highNodesPart11, Row0034Part11.hi⟩,
  ⟨highNodesPart12, Row0034Part12.hi⟩,
  ⟨highNodesPart13, Row0034Part13.hi⟩,
  ⟨highNodesPart14, Row0034Part14.hi⟩,
  ⟨highNodesPart15, Row0034Part15.hi⟩,
  ⟨highNodesPart16, Row0034Part16.hi⟩,
  ⟨highNodesPart17, Row0034Part17.hi⟩,
  ⟨highNodesPart18, Row0034Part18.hi⟩,
  ⟨highNodesPart19, Row0034Part19.hi⟩,
  ⟨highNodesPart20, Row0034Part20.hi⟩,
  ⟨highNodesPart21, Row0034Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x49c483c2f407a219ac97016669a3ea389e938367fcbd188f10a40cb088d0c19b1bf9a13b48d3a23c35cd2367cbf1f70c66419c86c5ec63daeb754ff5c6bc086864251080a7b8fa263ab530a139440566ad021997291e704a9a7282a3145d87f323fbc3f1432e4efb6fd73b36f44e0d5d11325ec249011724aa1000666f6851a337b96c965ea851c6f0adf6a9088c5e42c8d580c3e49b15ba04e55a179de7c25ffd8439d29ddfb35187a66845e4ee9b7fac5c3d43e796f4b6d78e156ba6203c2b183f978a8fac2e5c21f4795736c94126db9c7d8f1c31cb737434605b02961c7790fdd44320725cd2651d0264ecb88a2df1a63760f98d4c878ed39f9839ca12d1b5bdbedaafb9d6366818e37c95f6f13dc3c723c649b2181ec5a5ecb773b8d9e88922bd70c8aea17118a9525f7abe66b2f6685603b5177bada0445893d06e7a46e42423cc0b3c06c862a298afc29d6d20752a58e4a309c453cc6018c52e0ed3338bc81bd6188513d59d3d206ec4c9b13cc5cbfb664c3fbd467a7df5f0f98ff9b3bdb31e80a8b5ca84958b5cf02d833133c7e659efdff956a2ec66764a813aff028c1f934d00655a832588fa7451e85fb6db (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0034Part00.hi_sum,
    Row0034Part01.hi_sum,
    Row0034Part02.hi_sum,
    Row0034Part03.hi_sum,
    Row0034Part04.hi_sum,
    Row0034Part05.hi_sum,
    Row0034Part06.hi_sum,
    Row0034Part07.hi_sum,
    Row0034Part08.hi_sum,
    Row0034Part09.hi_sum,
    Row0034Part10.hi_sum,
    Row0034Part11.hi_sum,
    Row0034Part12.hi_sum,
    Row0034Part13.hi_sum,
    Row0034Part14.hi_sum,
    Row0034Part15.hi_sum,
    Row0034Part16.hi_sum,
    Row0034Part17.hi_sum,
    Row0034Part18.hi_sum,
    Row0034Part19.hi_sum,
    Row0034Part20.hi_sum,
    Row0034Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (33 : Fin 1000) = true := by
  have hlo : (rowAt (33 : Fin 1000).val).lo = 0x49c483c2f407a219ac97016669a3ea389e938367fcbd188f10a40cb088d0c19b1bf9a13b48d3a23c35cd2367cbf1f70c66419c86c5ec63daeb754ff5c6bc086864251080a7b8fa263ab530a139440566ad021997291e704a9a7282a3145d87f323fbc3f1432e4efb6fd73b36f44e0d5d11325ec249011724aa1000666f6851a337b96c965ea851c6f0adf6a9088c5e42c8d580c3e49b15ba04e55a179de7c25ffd8439d29ddfb35187a66845e4ee9b7fac5c3d43e796f4b6d78e156ba6203c2b183f978a8fac2e5c21f4795736c94126db9c7d8f1c31cb737434605b02961c7790fdd44320725cd2651d0264ecb88a2df1a63760f98d4c878ed39f9839ca12d1b5bdbedaafb9d6366818e37c95f6f13dc3c723c649b2181ec5a5ecb773b8d9e88922bd70c8aea17118a9525f7abe66b2f6685603b5177bada0445893d06e7a46e42423cc0b3c06c862a298afc29d6d20752a58e4a309c453cc6018c52e0ed3338bc81bd6188513d59d3d206ec4c9b13cc5cbfb664c3fbd467a7df5f0f98ff9b3bdb31e80a8b5ca84958b5cf02d833133c7e659efdff956a2ec66764a813aff028c1f934d00655a832588fa7451e85fb6d6 := by decide +kernel
  have hden : bracketDen (focusAt (33 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x49c483c2f407a219ac97016669a3ea389e938367fcbd188f10a40cb088d0c19b1bf9a13b48d3a23c35cd2367cbf1f70c66419c86c5ec63daeb754ff5c6bc086864251080a7b8fa263ab530a139440566ad021997291e704a9a7282a3145d87f323fbc3f1432e4efb6fd73b36f44e0d5d11325ec249011724aa1000666f6851a337b96c965ea851c6f0adf6a9088c5e42c8d580c3e49b15ba04e55a179de7c25ffd8439d29ddfb35187a66845e4ee9b7fac5c3d43e796f4b6d78e156ba6203c2b183f978a8fac2e5c21f4795736c94126db9c7d8f1c31cb737434605b02961c7790fdd44320725cd2651d0264ecb88a2df1a63760f98d4c878ed39f9839ca12d1b5bdbedaafb9d6366818e37c95f6f13dc3c723c649b2181ec5a5ecb773b8d9e88922bd70c8aea17118a9525f7abe66b2f6685603b5177bada0445893d06e7a46e42423cc0b3c06c862a298afc29d6d20752a58e4a309c453cc6018c52e0ed3338bc81bd6188513d59d3d206ec4c9b13cc5cbfb664c3fbd467a7df5f0f98ff9b3bdb31e80a8b5ca84958b5cf02d833133c7e659efdff956a2ec66764a813aff028c1f934d00655a832588fa7451e85fb6d6 : ℤ) + 5 = 0x49c483c2f407a219ac97016669a3ea389e938367fcbd188f10a40cb088d0c19b1bf9a13b48d3a23c35cd2367cbf1f70c66419c86c5ec63daeb754ff5c6bc086864251080a7b8fa263ab530a139440566ad021997291e704a9a7282a3145d87f323fbc3f1432e4efb6fd73b36f44e0d5d11325ec249011724aa1000666f6851a337b96c965ea851c6f0adf6a9088c5e42c8d580c3e49b15ba04e55a179de7c25ffd8439d29ddfb35187a66845e4ee9b7fac5c3d43e796f4b6d78e156ba6203c2b183f978a8fac2e5c21f4795736c94126db9c7d8f1c31cb737434605b02961c7790fdd44320725cd2651d0264ecb88a2df1a63760f98d4c878ed39f9839ca12d1b5bdbedaafb9d6366818e37c95f6f13dc3c723c649b2181ec5a5ecb773b8d9e88922bd70c8aea17118a9525f7abe66b2f6685603b5177bada0445893d06e7a46e42423cc0b3c06c862a298afc29d6d20752a58e4a309c453cc6018c52e0ed3338bc81bd6188513d59d3d206ec4c9b13cc5cbfb664c3fbd467a7df5f0f98ff9b3bdb31e80a8b5ca84958b5cf02d833133c7e659efdff956a2ec66764a813aff028c1f934d00655a832588fa7451e85fb6db by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0034 :
    betaHardy (catalogLo (33 : Fin 1000)) * betaHardy (catalogHi (33 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
