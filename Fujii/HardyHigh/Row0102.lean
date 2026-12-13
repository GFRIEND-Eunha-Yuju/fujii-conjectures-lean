import Fujii.HardyHigh.Row0102Part00
import Fujii.HardyHigh.Row0102Part01
import Fujii.HardyHigh.Row0102Part02
import Fujii.HardyHigh.Row0102Part03
import Fujii.HardyHigh.Row0102Part04
import Fujii.HardyHigh.Row0102Part05
import Fujii.HardyHigh.Row0102Part06
import Fujii.HardyHigh.Row0102Part07
import Fujii.HardyHigh.Row0102Part08
import Fujii.HardyHigh.Row0102Part09
import Fujii.HardyHigh.Row0102Part10
import Fujii.HardyHigh.Row0102Part11
import Fujii.HardyHigh.Row0102Part12
import Fujii.HardyHigh.Row0102Part13
import Fujii.HardyHigh.Row0102Part14
import Fujii.HardyHigh.Row0102Part15
import Fujii.HardyHigh.Row0102Part16
import Fujii.HardyHigh.Row0102Part17
import Fujii.HardyHigh.Row0102Part18
import Fujii.HardyHigh.Row0102Part19
import Fujii.HardyHigh.Row0102Part20
import Fujii.HardyHigh.Row0102Part21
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
  ⟨highNodesPart00, Row0102Part00.lo⟩,
  ⟨highNodesPart01, Row0102Part01.lo⟩,
  ⟨highNodesPart02, Row0102Part02.lo⟩,
  ⟨highNodesPart03, Row0102Part03.lo⟩,
  ⟨highNodesPart04, Row0102Part04.lo⟩,
  ⟨highNodesPart05, Row0102Part05.lo⟩,
  ⟨highNodesPart06, Row0102Part06.lo⟩,
  ⟨highNodesPart07, Row0102Part07.lo⟩,
  ⟨highNodesPart08, Row0102Part08.lo⟩,
  ⟨highNodesPart09, Row0102Part09.lo⟩,
  ⟨highNodesPart10, Row0102Part10.lo⟩,
  ⟨highNodesPart11, Row0102Part11.lo⟩,
  ⟨highNodesPart12, Row0102Part12.lo⟩,
  ⟨highNodesPart13, Row0102Part13.lo⟩,
  ⟨highNodesPart14, Row0102Part14.lo⟩,
  ⟨highNodesPart15, Row0102Part15.lo⟩,
  ⟨highNodesPart16, Row0102Part16.lo⟩,
  ⟨highNodesPart17, Row0102Part17.lo⟩,
  ⟨highNodesPart18, Row0102Part18.lo⟩,
  ⟨highNodesPart19, Row0102Part19.lo⟩,
  ⟨highNodesPart20, Row0102Part20.lo⟩,
  ⟨highNodesPart21, Row0102Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xac47cda7443cdfae8de76c5b39e2bfaa14aef0b60a1c9155db7cbb15c9281b1e50034223cd373af5b3eca497abd75ba81cc5b7ef0fe5448d9a2ae22b47fa2c0165279de71b9ed07e334b672ffb43bd2b1234d7a839122e3b723ebe0fd37a9ac373e0bd05d3f1dcd1dd90b8fdbef19b12c8b3646cdecdbf15f1ec411195212d9dcf91db0e010ace1cbf30193e95323ce03c3422e08cfe348d8329b47c107dbbf4973fe1d11fd4ee6f6476d240804a755fa739c20074a9af64969b1ceff6057d17eb7a82fa21bd22f4d48fdd2a0b1e1e6e813713aa851d686b5eed4638c764b9e14f8ce371b132c71e8961b663b4dac2594af017236b01ce505a7bb2ccf6a5157fb37f81d08ac6e18dff291e0dae7a994240d50d2d6b525a7a5ce241c069a392cff3f8cdec29e1f0a0511febac1139d574aba7aa722a9e46fb47a6178c719589aa310ac7caf78d5f69cb376a82d7122701d787d4db60812e29fe31393a818570f96dfaf766116f7556230344aec821608051a12c8e83b956fc7ae7841b95157c4b8e91465e734b934701546e8e2acb67a84da8fe3b9dd01f55a3f962d887e109eb1d2acb7c29f3fa7d4538c748f24b554e81 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0102Part00.lo_sum,
    Row0102Part01.lo_sum,
    Row0102Part02.lo_sum,
    Row0102Part03.lo_sum,
    Row0102Part04.lo_sum,
    Row0102Part05.lo_sum,
    Row0102Part06.lo_sum,
    Row0102Part07.lo_sum,
    Row0102Part08.lo_sum,
    Row0102Part09.lo_sum,
    Row0102Part10.lo_sum,
    Row0102Part11.lo_sum,
    Row0102Part12.lo_sum,
    Row0102Part13.lo_sum,
    Row0102Part14.lo_sum,
    Row0102Part15.lo_sum,
    Row0102Part16.lo_sum,
    Row0102Part17.lo_sum,
    Row0102Part18.lo_sum,
    Row0102Part19.lo_sum,
    Row0102Part20.lo_sum,
    Row0102Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0102Part00.hi⟩,
  ⟨highNodesPart01, Row0102Part01.hi⟩,
  ⟨highNodesPart02, Row0102Part02.hi⟩,
  ⟨highNodesPart03, Row0102Part03.hi⟩,
  ⟨highNodesPart04, Row0102Part04.hi⟩,
  ⟨highNodesPart05, Row0102Part05.hi⟩,
  ⟨highNodesPart06, Row0102Part06.hi⟩,
  ⟨highNodesPart07, Row0102Part07.hi⟩,
  ⟨highNodesPart08, Row0102Part08.hi⟩,
  ⟨highNodesPart09, Row0102Part09.hi⟩,
  ⟨highNodesPart10, Row0102Part10.hi⟩,
  ⟨highNodesPart11, Row0102Part11.hi⟩,
  ⟨highNodesPart12, Row0102Part12.hi⟩,
  ⟨highNodesPart13, Row0102Part13.hi⟩,
  ⟨highNodesPart14, Row0102Part14.hi⟩,
  ⟨highNodesPart15, Row0102Part15.hi⟩,
  ⟨highNodesPart16, Row0102Part16.hi⟩,
  ⟨highNodesPart17, Row0102Part17.hi⟩,
  ⟨highNodesPart18, Row0102Part18.hi⟩,
  ⟨highNodesPart19, Row0102Part19.hi⟩,
  ⟨highNodesPart20, Row0102Part20.hi⟩,
  ⟨highNodesPart21, Row0102Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xac47cda7443cdfae8de76c5b39e2bfaa14aef0b60a1c9155db7cbb15c9281b1e50034223cd373af5b3eca497abd75ba81cc5b7ef0fe5448d9a2ae22b47fa2c0165279de71b9ed07e334b672ffb43bd2b1234d7a839122e3b723ebe0fd37a9ac373e0bd05d3f1dcd1dd90b8fdbef19b12c8b3646cdecdbf15f1ec411195212d9dcf91db0e010ace1cbf30193e95323ce03c3422e08cfe348d8329b47c107dbbf4973fe1d11fd4ee6f6476d240804a755fa739c20074a9af64969b1ceff6057d17eb7a82fa21bd22f4d48fdd2a0b1e1e6e813713aa851d686b5eed4638c764b9e14f8ce371b132c71e8961b663b4dac2594af017236b01ce505a7bb2ccf6a5157fb37f81d08ac6e18dff291e0dae7a994240d50d2d6b525a7a5ce241c069a392cff3f8cdec29e1f0a0511febac1139d574aba7aa722a9e46fb47a6178c719589aa310ac7caf78d5f69cb376a82d7122701d787d4db60812e29fe31393a818570f96dfaf766116f7556230344aec821608051a12c8e83b956fc7ae7841b95157c4b8e91465e734b934701546e8e2acb67a84da8fe3b9dd01f55a3f962d887e109eb1d2acb7c29f3fa7d4538c748f24b554e86 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0102Part00.hi_sum,
    Row0102Part01.hi_sum,
    Row0102Part02.hi_sum,
    Row0102Part03.hi_sum,
    Row0102Part04.hi_sum,
    Row0102Part05.hi_sum,
    Row0102Part06.hi_sum,
    Row0102Part07.hi_sum,
    Row0102Part08.hi_sum,
    Row0102Part09.hi_sum,
    Row0102Part10.hi_sum,
    Row0102Part11.hi_sum,
    Row0102Part12.hi_sum,
    Row0102Part13.hi_sum,
    Row0102Part14.hi_sum,
    Row0102Part15.hi_sum,
    Row0102Part16.hi_sum,
    Row0102Part17.hi_sum,
    Row0102Part18.hi_sum,
    Row0102Part19.hi_sum,
    Row0102Part20.hi_sum,
    Row0102Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (101 : Fin 1000) = true := by
  have hlo : (rowAt (101 : Fin 1000).val).lo = 0xac47cda7443cdfae8de76c5b39e2bfaa14aef0b60a1c9155db7cbb15c9281b1e50034223cd373af5b3eca497abd75ba81cc5b7ef0fe5448d9a2ae22b47fa2c0165279de71b9ed07e334b672ffb43bd2b1234d7a839122e3b723ebe0fd37a9ac373e0bd05d3f1dcd1dd90b8fdbef19b12c8b3646cdecdbf15f1ec411195212d9dcf91db0e010ace1cbf30193e95323ce03c3422e08cfe348d8329b47c107dbbf4973fe1d11fd4ee6f6476d240804a755fa739c20074a9af64969b1ceff6057d17eb7a82fa21bd22f4d48fdd2a0b1e1e6e813713aa851d686b5eed4638c764b9e14f8ce371b132c71e8961b663b4dac2594af017236b01ce505a7bb2ccf6a5157fb37f81d08ac6e18dff291e0dae7a994240d50d2d6b525a7a5ce241c069a392cff3f8cdec29e1f0a0511febac1139d574aba7aa722a9e46fb47a6178c719589aa310ac7caf78d5f69cb376a82d7122701d787d4db60812e29fe31393a818570f96dfaf766116f7556230344aec821608051a12c8e83b956fc7ae7841b95157c4b8e91465e734b934701546e8e2acb67a84da8fe3b9dd01f55a3f962d887e109eb1d2acb7c29f3fa7d4538c748f24b554e81 := by decide +kernel
  have hden : bracketDen (focusAt (101 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xac47cda7443cdfae8de76c5b39e2bfaa14aef0b60a1c9155db7cbb15c9281b1e50034223cd373af5b3eca497abd75ba81cc5b7ef0fe5448d9a2ae22b47fa2c0165279de71b9ed07e334b672ffb43bd2b1234d7a839122e3b723ebe0fd37a9ac373e0bd05d3f1dcd1dd90b8fdbef19b12c8b3646cdecdbf15f1ec411195212d9dcf91db0e010ace1cbf30193e95323ce03c3422e08cfe348d8329b47c107dbbf4973fe1d11fd4ee6f6476d240804a755fa739c20074a9af64969b1ceff6057d17eb7a82fa21bd22f4d48fdd2a0b1e1e6e813713aa851d686b5eed4638c764b9e14f8ce371b132c71e8961b663b4dac2594af017236b01ce505a7bb2ccf6a5157fb37f81d08ac6e18dff291e0dae7a994240d50d2d6b525a7a5ce241c069a392cff3f8cdec29e1f0a0511febac1139d574aba7aa722a9e46fb47a6178c719589aa310ac7caf78d5f69cb376a82d7122701d787d4db60812e29fe31393a818570f96dfaf766116f7556230344aec821608051a12c8e83b956fc7ae7841b95157c4b8e91465e734b934701546e8e2acb67a84da8fe3b9dd01f55a3f962d887e109eb1d2acb7c29f3fa7d4538c748f24b554e81 : ℤ) + 5 = 0xac47cda7443cdfae8de76c5b39e2bfaa14aef0b60a1c9155db7cbb15c9281b1e50034223cd373af5b3eca497abd75ba81cc5b7ef0fe5448d9a2ae22b47fa2c0165279de71b9ed07e334b672ffb43bd2b1234d7a839122e3b723ebe0fd37a9ac373e0bd05d3f1dcd1dd90b8fdbef19b12c8b3646cdecdbf15f1ec411195212d9dcf91db0e010ace1cbf30193e95323ce03c3422e08cfe348d8329b47c107dbbf4973fe1d11fd4ee6f6476d240804a755fa739c20074a9af64969b1ceff6057d17eb7a82fa21bd22f4d48fdd2a0b1e1e6e813713aa851d686b5eed4638c764b9e14f8ce371b132c71e8961b663b4dac2594af017236b01ce505a7bb2ccf6a5157fb37f81d08ac6e18dff291e0dae7a994240d50d2d6b525a7a5ce241c069a392cff3f8cdec29e1f0a0511febac1139d574aba7aa722a9e46fb47a6178c719589aa310ac7caf78d5f69cb376a82d7122701d787d4db60812e29fe31393a818570f96dfaf766116f7556230344aec821608051a12c8e83b956fc7ae7841b95157c4b8e91465e734b934701546e8e2acb67a84da8fe3b9dd01f55a3f962d887e109eb1d2acb7c29f3fa7d4538c748f24b554e86 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0102 :
    betaHardy (catalogLo (101 : Fin 1000)) * betaHardy (catalogHi (101 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
