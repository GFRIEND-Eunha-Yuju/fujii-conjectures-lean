import Fujii.HardyHigh.Row0052Part00
import Fujii.HardyHigh.Row0052Part01
import Fujii.HardyHigh.Row0052Part02
import Fujii.HardyHigh.Row0052Part03
import Fujii.HardyHigh.Row0052Part04
import Fujii.HardyHigh.Row0052Part05
import Fujii.HardyHigh.Row0052Part06
import Fujii.HardyHigh.Row0052Part07
import Fujii.HardyHigh.Row0052Part08
import Fujii.HardyHigh.Row0052Part09
import Fujii.HardyHigh.Row0052Part10
import Fujii.HardyHigh.Row0052Part11
import Fujii.HardyHigh.Row0052Part12
import Fujii.HardyHigh.Row0052Part13
import Fujii.HardyHigh.Row0052Part14
import Fujii.HardyHigh.Row0052Part15
import Fujii.HardyHigh.Row0052Part16
import Fujii.HardyHigh.Row0052Part17
import Fujii.HardyHigh.Row0052Part18
import Fujii.HardyHigh.Row0052Part19
import Fujii.HardyHigh.Row0052Part20
import Fujii.HardyHigh.Row0052Part21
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
  ⟨highNodesPart00, Row0052Part00.lo⟩,
  ⟨highNodesPart01, Row0052Part01.lo⟩,
  ⟨highNodesPart02, Row0052Part02.lo⟩,
  ⟨highNodesPart03, Row0052Part03.lo⟩,
  ⟨highNodesPart04, Row0052Part04.lo⟩,
  ⟨highNodesPart05, Row0052Part05.lo⟩,
  ⟨highNodesPart06, Row0052Part06.lo⟩,
  ⟨highNodesPart07, Row0052Part07.lo⟩,
  ⟨highNodesPart08, Row0052Part08.lo⟩,
  ⟨highNodesPart09, Row0052Part09.lo⟩,
  ⟨highNodesPart10, Row0052Part10.lo⟩,
  ⟨highNodesPart11, Row0052Part11.lo⟩,
  ⟨highNodesPart12, Row0052Part12.lo⟩,
  ⟨highNodesPart13, Row0052Part13.lo⟩,
  ⟨highNodesPart14, Row0052Part14.lo⟩,
  ⟨highNodesPart15, Row0052Part15.lo⟩,
  ⟨highNodesPart16, Row0052Part16.lo⟩,
  ⟨highNodesPart17, Row0052Part17.lo⟩,
  ⟨highNodesPart18, Row0052Part18.lo⟩,
  ⟨highNodesPart19, Row0052Part19.lo⟩,
  ⟨highNodesPart20, Row0052Part20.lo⟩,
  ⟨highNodesPart21, Row0052Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x66243188abc5b756e63c0329de8bfa611a5c8abf531375de414e2a446fe91a4330a2af74b85a68317e65f355f4abdbdd699c994ef56dca8bc92877a69dfbc230893bbd12529a1a1d60afa0b5ea1aa6b2a4e0d01f08e51cee28d9d1586829f8504efdecab03769cc26552ce97b3fff758ecfeb4fd6b967375e730e3b98783e032355192c754289c173cbbead7ddb30b9e51d1ae221cd971db63ee2f2c219b0feca28ed54bb71e56907fb64a7e894e6ffeab7aaf7d20cc126307cb39f6583859a945ba6882c4c7ef8ccd436178559ab0c4aec1741b039c3b56d846a4950e6573707f19f52347cce5f6e5fa1b1d96e2514dd9520182da359aa8ec3b0cc3858a94caf7d3ab030e0784ef972354221796bc127d707936cb94dabc1c7b7cebb41ea0d7799f0bf7235536986506a019ceacf5c112803ac5e30eb098f37ae65c5fc8b35586a1e23fd6c8b3d1faf2ef9160d70a23a47dce9b9a58ff11f758f165c408e209040bdda08171101f81b02b1f1a66b5717b7894b00562ffff7763fe12c551ddc6e0d0535f8c73019a483486b26662505da67fa8739ed9df32a474822766eb9ab7e29c1812d5f4e0953a3dc1cecaf1b1033e (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0052Part00.lo_sum,
    Row0052Part01.lo_sum,
    Row0052Part02.lo_sum,
    Row0052Part03.lo_sum,
    Row0052Part04.lo_sum,
    Row0052Part05.lo_sum,
    Row0052Part06.lo_sum,
    Row0052Part07.lo_sum,
    Row0052Part08.lo_sum,
    Row0052Part09.lo_sum,
    Row0052Part10.lo_sum,
    Row0052Part11.lo_sum,
    Row0052Part12.lo_sum,
    Row0052Part13.lo_sum,
    Row0052Part14.lo_sum,
    Row0052Part15.lo_sum,
    Row0052Part16.lo_sum,
    Row0052Part17.lo_sum,
    Row0052Part18.lo_sum,
    Row0052Part19.lo_sum,
    Row0052Part20.lo_sum,
    Row0052Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0052Part00.hi⟩,
  ⟨highNodesPart01, Row0052Part01.hi⟩,
  ⟨highNodesPart02, Row0052Part02.hi⟩,
  ⟨highNodesPart03, Row0052Part03.hi⟩,
  ⟨highNodesPart04, Row0052Part04.hi⟩,
  ⟨highNodesPart05, Row0052Part05.hi⟩,
  ⟨highNodesPart06, Row0052Part06.hi⟩,
  ⟨highNodesPart07, Row0052Part07.hi⟩,
  ⟨highNodesPart08, Row0052Part08.hi⟩,
  ⟨highNodesPart09, Row0052Part09.hi⟩,
  ⟨highNodesPart10, Row0052Part10.hi⟩,
  ⟨highNodesPart11, Row0052Part11.hi⟩,
  ⟨highNodesPart12, Row0052Part12.hi⟩,
  ⟨highNodesPart13, Row0052Part13.hi⟩,
  ⟨highNodesPart14, Row0052Part14.hi⟩,
  ⟨highNodesPart15, Row0052Part15.hi⟩,
  ⟨highNodesPart16, Row0052Part16.hi⟩,
  ⟨highNodesPart17, Row0052Part17.hi⟩,
  ⟨highNodesPart18, Row0052Part18.hi⟩,
  ⟨highNodesPart19, Row0052Part19.hi⟩,
  ⟨highNodesPart20, Row0052Part20.hi⟩,
  ⟨highNodesPart21, Row0052Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x66243188abc5b756e63c0329de8bfa611a5c8abf531375de414e2a446fe91a4330a2af74b85a68317e65f355f4abdbdd699c994ef56dca8bc92877a69dfbc230893bbd12529a1a1d60afa0b5ea1aa6b2a4e0d01f08e51cee28d9d1586829f8504efdecab03769cc26552ce97b3fff758ecfeb4fd6b967375e730e3b98783e032355192c754289c173cbbead7ddb30b9e51d1ae221cd971db63ee2f2c219b0feca28ed54bb71e56907fb64a7e894e6ffeab7aaf7d20cc126307cb39f6583859a945ba6882c4c7ef8ccd436178559ab0c4aec1741b039c3b56d846a4950e6573707f19f52347cce5f6e5fa1b1d96e2514dd9520182da359aa8ec3b0cc3858a94caf7d3ab030e0784ef972354221796bc127d707936cb94dabc1c7b7cebb41ea0d7799f0bf7235536986506a019ceacf5c112803ac5e30eb098f37ae65c5fc8b35586a1e23fd6c8b3d1faf2ef9160d70a23a47dce9b9a58ff11f758f165c408e209040bdda08171101f81b02b1f1a66b5717b7894b00562ffff7763fe12c551ddc6e0d0535f8c73019a483486b26662505da67fa8739ed9df32a474822766eb9ab7e29c1812d5f4e0953a3dc1cecaf1b10343 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0052Part00.hi_sum,
    Row0052Part01.hi_sum,
    Row0052Part02.hi_sum,
    Row0052Part03.hi_sum,
    Row0052Part04.hi_sum,
    Row0052Part05.hi_sum,
    Row0052Part06.hi_sum,
    Row0052Part07.hi_sum,
    Row0052Part08.hi_sum,
    Row0052Part09.hi_sum,
    Row0052Part10.hi_sum,
    Row0052Part11.hi_sum,
    Row0052Part12.hi_sum,
    Row0052Part13.hi_sum,
    Row0052Part14.hi_sum,
    Row0052Part15.hi_sum,
    Row0052Part16.hi_sum,
    Row0052Part17.hi_sum,
    Row0052Part18.hi_sum,
    Row0052Part19.hi_sum,
    Row0052Part20.hi_sum,
    Row0052Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (51 : Fin 1000) = true := by
  have hlo : (rowAt (51 : Fin 1000).val).lo = 0x66243188abc5b756e63c0329de8bfa611a5c8abf531375de414e2a446fe91a4330a2af74b85a68317e65f355f4abdbdd699c994ef56dca8bc92877a69dfbc230893bbd12529a1a1d60afa0b5ea1aa6b2a4e0d01f08e51cee28d9d1586829f8504efdecab03769cc26552ce97b3fff758ecfeb4fd6b967375e730e3b98783e032355192c754289c173cbbead7ddb30b9e51d1ae221cd971db63ee2f2c219b0feca28ed54bb71e56907fb64a7e894e6ffeab7aaf7d20cc126307cb39f6583859a945ba6882c4c7ef8ccd436178559ab0c4aec1741b039c3b56d846a4950e6573707f19f52347cce5f6e5fa1b1d96e2514dd9520182da359aa8ec3b0cc3858a94caf7d3ab030e0784ef972354221796bc127d707936cb94dabc1c7b7cebb41ea0d7799f0bf7235536986506a019ceacf5c112803ac5e30eb098f37ae65c5fc8b35586a1e23fd6c8b3d1faf2ef9160d70a23a47dce9b9a58ff11f758f165c408e209040bdda08171101f81b02b1f1a66b5717b7894b00562ffff7763fe12c551ddc6e0d0535f8c73019a483486b26662505da67fa8739ed9df32a474822766eb9ab7e29c1812d5f4e0953a3dc1cecaf1b1033e := by decide +kernel
  have hden : bracketDen (focusAt (51 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x66243188abc5b756e63c0329de8bfa611a5c8abf531375de414e2a446fe91a4330a2af74b85a68317e65f355f4abdbdd699c994ef56dca8bc92877a69dfbc230893bbd12529a1a1d60afa0b5ea1aa6b2a4e0d01f08e51cee28d9d1586829f8504efdecab03769cc26552ce97b3fff758ecfeb4fd6b967375e730e3b98783e032355192c754289c173cbbead7ddb30b9e51d1ae221cd971db63ee2f2c219b0feca28ed54bb71e56907fb64a7e894e6ffeab7aaf7d20cc126307cb39f6583859a945ba6882c4c7ef8ccd436178559ab0c4aec1741b039c3b56d846a4950e6573707f19f52347cce5f6e5fa1b1d96e2514dd9520182da359aa8ec3b0cc3858a94caf7d3ab030e0784ef972354221796bc127d707936cb94dabc1c7b7cebb41ea0d7799f0bf7235536986506a019ceacf5c112803ac5e30eb098f37ae65c5fc8b35586a1e23fd6c8b3d1faf2ef9160d70a23a47dce9b9a58ff11f758f165c408e209040bdda08171101f81b02b1f1a66b5717b7894b00562ffff7763fe12c551ddc6e0d0535f8c73019a483486b26662505da67fa8739ed9df32a474822766eb9ab7e29c1812d5f4e0953a3dc1cecaf1b1033e : ℤ) + 5 = 0x66243188abc5b756e63c0329de8bfa611a5c8abf531375de414e2a446fe91a4330a2af74b85a68317e65f355f4abdbdd699c994ef56dca8bc92877a69dfbc230893bbd12529a1a1d60afa0b5ea1aa6b2a4e0d01f08e51cee28d9d1586829f8504efdecab03769cc26552ce97b3fff758ecfeb4fd6b967375e730e3b98783e032355192c754289c173cbbead7ddb30b9e51d1ae221cd971db63ee2f2c219b0feca28ed54bb71e56907fb64a7e894e6ffeab7aaf7d20cc126307cb39f6583859a945ba6882c4c7ef8ccd436178559ab0c4aec1741b039c3b56d846a4950e6573707f19f52347cce5f6e5fa1b1d96e2514dd9520182da359aa8ec3b0cc3858a94caf7d3ab030e0784ef972354221796bc127d707936cb94dabc1c7b7cebb41ea0d7799f0bf7235536986506a019ceacf5c112803ac5e30eb098f37ae65c5fc8b35586a1e23fd6c8b3d1faf2ef9160d70a23a47dce9b9a58ff11f758f165c408e209040bdda08171101f81b02b1f1a66b5717b7894b00562ffff7763fe12c551ddc6e0d0535f8c73019a483486b26662505da67fa8739ed9df32a474822766eb9ab7e29c1812d5f4e0953a3dc1cecaf1b10343 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0052 :
    betaHardy (catalogLo (51 : Fin 1000)) * betaHardy (catalogHi (51 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
