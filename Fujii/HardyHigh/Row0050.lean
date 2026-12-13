import Fujii.HardyHigh.Row0050Part00
import Fujii.HardyHigh.Row0050Part01
import Fujii.HardyHigh.Row0050Part02
import Fujii.HardyHigh.Row0050Part03
import Fujii.HardyHigh.Row0050Part04
import Fujii.HardyHigh.Row0050Part05
import Fujii.HardyHigh.Row0050Part06
import Fujii.HardyHigh.Row0050Part07
import Fujii.HardyHigh.Row0050Part08
import Fujii.HardyHigh.Row0050Part09
import Fujii.HardyHigh.Row0050Part10
import Fujii.HardyHigh.Row0050Part11
import Fujii.HardyHigh.Row0050Part12
import Fujii.HardyHigh.Row0050Part13
import Fujii.HardyHigh.Row0050Part14
import Fujii.HardyHigh.Row0050Part15
import Fujii.HardyHigh.Row0050Part16
import Fujii.HardyHigh.Row0050Part17
import Fujii.HardyHigh.Row0050Part18
import Fujii.HardyHigh.Row0050Part19
import Fujii.HardyHigh.Row0050Part20
import Fujii.HardyHigh.Row0050Part21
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
  ⟨highNodesPart00, Row0050Part00.lo⟩,
  ⟨highNodesPart01, Row0050Part01.lo⟩,
  ⟨highNodesPart02, Row0050Part02.lo⟩,
  ⟨highNodesPart03, Row0050Part03.lo⟩,
  ⟨highNodesPart04, Row0050Part04.lo⟩,
  ⟨highNodesPart05, Row0050Part05.lo⟩,
  ⟨highNodesPart06, Row0050Part06.lo⟩,
  ⟨highNodesPart07, Row0050Part07.lo⟩,
  ⟨highNodesPart08, Row0050Part08.lo⟩,
  ⟨highNodesPart09, Row0050Part09.lo⟩,
  ⟨highNodesPart10, Row0050Part10.lo⟩,
  ⟨highNodesPart11, Row0050Part11.lo⟩,
  ⟨highNodesPart12, Row0050Part12.lo⟩,
  ⟨highNodesPart13, Row0050Part13.lo⟩,
  ⟨highNodesPart14, Row0050Part14.lo⟩,
  ⟨highNodesPart15, Row0050Part15.lo⟩,
  ⟨highNodesPart16, Row0050Part16.lo⟩,
  ⟨highNodesPart17, Row0050Part17.lo⟩,
  ⟨highNodesPart18, Row0050Part18.lo⟩,
  ⟨highNodesPart19, Row0050Part19.lo⟩,
  ⟨highNodesPart20, Row0050Part20.lo⟩,
  ⟨highNodesPart21, Row0050Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x62c15b5e385226783c4c8845b12573c7bf27d5c6353e2f1bb62f55a776c22e4def425f7b2be61524e94f4513df59e51e2e4c9632926f81101f240cb0c4cea732f6a5f18f979df1256e2484661f7921ab63b5e155223d89e75126375b35d7a52fa94b7a8d1a493b1ae312361a60e0bb0f48ba4282803d41ef91a86cf91e80b815155cc44030fd86878f6d3849fa9430d017bfea61cc6d20627cec0f0839ae9551f2de8af0b0cf9bca95366da8fd62800f63d3f4f1823d220206b9a2a04057d861a3ae8db70bf95508617fc95c930e4d6d83f4f768f94728e3248992c15a67a509444a8b95c0751fbf4fd90196d5daf3e582675a390ee460a36b000e462c65c50eba41eabc26ddd2d3c2a1a930097abf34de923ba4cf7a371b4a7ca683c3a1ecc666da5958cd7c29ecba7afa453c19ebf5fab3772117ebd66ad9244183ca4e584c314a783279afd02fb50844f61ff1df2952e76e835b3298fd18dc2e9e810bd97dd5054cac4de7759e2bcc8e108912af11556fa0d966981d52aef5fad341ca38328aaa1c4b2f956f0b983e2ff3f77ff5ae72c0f259d1839b8f4bd0e64daf37c201e353239e94563a952efc204870c0427590 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0050Part00.lo_sum,
    Row0050Part01.lo_sum,
    Row0050Part02.lo_sum,
    Row0050Part03.lo_sum,
    Row0050Part04.lo_sum,
    Row0050Part05.lo_sum,
    Row0050Part06.lo_sum,
    Row0050Part07.lo_sum,
    Row0050Part08.lo_sum,
    Row0050Part09.lo_sum,
    Row0050Part10.lo_sum,
    Row0050Part11.lo_sum,
    Row0050Part12.lo_sum,
    Row0050Part13.lo_sum,
    Row0050Part14.lo_sum,
    Row0050Part15.lo_sum,
    Row0050Part16.lo_sum,
    Row0050Part17.lo_sum,
    Row0050Part18.lo_sum,
    Row0050Part19.lo_sum,
    Row0050Part20.lo_sum,
    Row0050Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0050Part00.hi⟩,
  ⟨highNodesPart01, Row0050Part01.hi⟩,
  ⟨highNodesPart02, Row0050Part02.hi⟩,
  ⟨highNodesPart03, Row0050Part03.hi⟩,
  ⟨highNodesPart04, Row0050Part04.hi⟩,
  ⟨highNodesPart05, Row0050Part05.hi⟩,
  ⟨highNodesPart06, Row0050Part06.hi⟩,
  ⟨highNodesPart07, Row0050Part07.hi⟩,
  ⟨highNodesPart08, Row0050Part08.hi⟩,
  ⟨highNodesPart09, Row0050Part09.hi⟩,
  ⟨highNodesPart10, Row0050Part10.hi⟩,
  ⟨highNodesPart11, Row0050Part11.hi⟩,
  ⟨highNodesPart12, Row0050Part12.hi⟩,
  ⟨highNodesPart13, Row0050Part13.hi⟩,
  ⟨highNodesPart14, Row0050Part14.hi⟩,
  ⟨highNodesPart15, Row0050Part15.hi⟩,
  ⟨highNodesPart16, Row0050Part16.hi⟩,
  ⟨highNodesPart17, Row0050Part17.hi⟩,
  ⟨highNodesPart18, Row0050Part18.hi⟩,
  ⟨highNodesPart19, Row0050Part19.hi⟩,
  ⟨highNodesPart20, Row0050Part20.hi⟩,
  ⟨highNodesPart21, Row0050Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x62c15b5e385226783c4c8845b12573c7bf27d5c6353e2f1bb62f55a776c22e4def425f7b2be61524e94f4513df59e51e2e4c9632926f81101f240cb0c4cea732f6a5f18f979df1256e2484661f7921ab63b5e155223d89e75126375b35d7a52fa94b7a8d1a493b1ae312361a60e0bb0f48ba4282803d41ef91a86cf91e80b815155cc44030fd86878f6d3849fa9430d017bfea61cc6d20627cec0f0839ae9551f2de8af0b0cf9bca95366da8fd62800f63d3f4f1823d220206b9a2a04057d861a3ae8db70bf95508617fc95c930e4d6d83f4f768f94728e3248992c15a67a509444a8b95c0751fbf4fd90196d5daf3e582675a390ee460a36b000e462c65c50eba41eabc26ddd2d3c2a1a930097abf34de923ba4cf7a371b4a7ca683c3a1ecc666da5958cd7c29ecba7afa453c19ebf5fab3772117ebd66ad9244183ca4e584c314a783279afd02fb50844f61ff1df2952e76e835b3298fd18dc2e9e810bd97dd5054cac4de7759e2bcc8e108912af11556fa0d966981d52aef5fad341ca38328aaa1c4b2f956f0b983e2ff3f77ff5ae72c0f259d1839b8f4bd0e64daf37c201e353239e94563a952efc204870c0427595 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0050Part00.hi_sum,
    Row0050Part01.hi_sum,
    Row0050Part02.hi_sum,
    Row0050Part03.hi_sum,
    Row0050Part04.hi_sum,
    Row0050Part05.hi_sum,
    Row0050Part06.hi_sum,
    Row0050Part07.hi_sum,
    Row0050Part08.hi_sum,
    Row0050Part09.hi_sum,
    Row0050Part10.hi_sum,
    Row0050Part11.hi_sum,
    Row0050Part12.hi_sum,
    Row0050Part13.hi_sum,
    Row0050Part14.hi_sum,
    Row0050Part15.hi_sum,
    Row0050Part16.hi_sum,
    Row0050Part17.hi_sum,
    Row0050Part18.hi_sum,
    Row0050Part19.hi_sum,
    Row0050Part20.hi_sum,
    Row0050Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (49 : Fin 1000) = true := by
  have hlo : (rowAt (49 : Fin 1000).val).lo = 0x62c15b5e385226783c4c8845b12573c7bf27d5c6353e2f1bb62f55a776c22e4def425f7b2be61524e94f4513df59e51e2e4c9632926f81101f240cb0c4cea732f6a5f18f979df1256e2484661f7921ab63b5e155223d89e75126375b35d7a52fa94b7a8d1a493b1ae312361a60e0bb0f48ba4282803d41ef91a86cf91e80b815155cc44030fd86878f6d3849fa9430d017bfea61cc6d20627cec0f0839ae9551f2de8af0b0cf9bca95366da8fd62800f63d3f4f1823d220206b9a2a04057d861a3ae8db70bf95508617fc95c930e4d6d83f4f768f94728e3248992c15a67a509444a8b95c0751fbf4fd90196d5daf3e582675a390ee460a36b000e462c65c50eba41eabc26ddd2d3c2a1a930097abf34de923ba4cf7a371b4a7ca683c3a1ecc666da5958cd7c29ecba7afa453c19ebf5fab3772117ebd66ad9244183ca4e584c314a783279afd02fb50844f61ff1df2952e76e835b3298fd18dc2e9e810bd97dd5054cac4de7759e2bcc8e108912af11556fa0d966981d52aef5fad341ca38328aaa1c4b2f956f0b983e2ff3f77ff5ae72c0f259d1839b8f4bd0e64daf37c201e353239e94563a952efc204870c0427590 := by decide +kernel
  have hden : bracketDen (focusAt (49 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x62c15b5e385226783c4c8845b12573c7bf27d5c6353e2f1bb62f55a776c22e4def425f7b2be61524e94f4513df59e51e2e4c9632926f81101f240cb0c4cea732f6a5f18f979df1256e2484661f7921ab63b5e155223d89e75126375b35d7a52fa94b7a8d1a493b1ae312361a60e0bb0f48ba4282803d41ef91a86cf91e80b815155cc44030fd86878f6d3849fa9430d017bfea61cc6d20627cec0f0839ae9551f2de8af0b0cf9bca95366da8fd62800f63d3f4f1823d220206b9a2a04057d861a3ae8db70bf95508617fc95c930e4d6d83f4f768f94728e3248992c15a67a509444a8b95c0751fbf4fd90196d5daf3e582675a390ee460a36b000e462c65c50eba41eabc26ddd2d3c2a1a930097abf34de923ba4cf7a371b4a7ca683c3a1ecc666da5958cd7c29ecba7afa453c19ebf5fab3772117ebd66ad9244183ca4e584c314a783279afd02fb50844f61ff1df2952e76e835b3298fd18dc2e9e810bd97dd5054cac4de7759e2bcc8e108912af11556fa0d966981d52aef5fad341ca38328aaa1c4b2f956f0b983e2ff3f77ff5ae72c0f259d1839b8f4bd0e64daf37c201e353239e94563a952efc204870c0427590 : ℤ) + 5 = 0x62c15b5e385226783c4c8845b12573c7bf27d5c6353e2f1bb62f55a776c22e4def425f7b2be61524e94f4513df59e51e2e4c9632926f81101f240cb0c4cea732f6a5f18f979df1256e2484661f7921ab63b5e155223d89e75126375b35d7a52fa94b7a8d1a493b1ae312361a60e0bb0f48ba4282803d41ef91a86cf91e80b815155cc44030fd86878f6d3849fa9430d017bfea61cc6d20627cec0f0839ae9551f2de8af0b0cf9bca95366da8fd62800f63d3f4f1823d220206b9a2a04057d861a3ae8db70bf95508617fc95c930e4d6d83f4f768f94728e3248992c15a67a509444a8b95c0751fbf4fd90196d5daf3e582675a390ee460a36b000e462c65c50eba41eabc26ddd2d3c2a1a930097abf34de923ba4cf7a371b4a7ca683c3a1ecc666da5958cd7c29ecba7afa453c19ebf5fab3772117ebd66ad9244183ca4e584c314a783279afd02fb50844f61ff1df2952e76e835b3298fd18dc2e9e810bd97dd5054cac4de7759e2bcc8e108912af11556fa0d966981d52aef5fad341ca38328aaa1c4b2f956f0b983e2ff3f77ff5ae72c0f259d1839b8f4bd0e64daf37c201e353239e94563a952efc204870c0427595 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0050 :
    betaHardy (catalogLo (49 : Fin 1000)) * betaHardy (catalogHi (49 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
