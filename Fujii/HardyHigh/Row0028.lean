import Fujii.HardyHigh.Row0028Part00
import Fujii.HardyHigh.Row0028Part01
import Fujii.HardyHigh.Row0028Part02
import Fujii.HardyHigh.Row0028Part03
import Fujii.HardyHigh.Row0028Part04
import Fujii.HardyHigh.Row0028Part05
import Fujii.HardyHigh.Row0028Part06
import Fujii.HardyHigh.Row0028Part07
import Fujii.HardyHigh.Row0028Part08
import Fujii.HardyHigh.Row0028Part09
import Fujii.HardyHigh.Row0028Part10
import Fujii.HardyHigh.Row0028Part11
import Fujii.HardyHigh.Row0028Part12
import Fujii.HardyHigh.Row0028Part13
import Fujii.HardyHigh.Row0028Part14
import Fujii.HardyHigh.Row0028Part15
import Fujii.HardyHigh.Row0028Part16
import Fujii.HardyHigh.Row0028Part17
import Fujii.HardyHigh.Row0028Part18
import Fujii.HardyHigh.Row0028Part19
import Fujii.HardyHigh.Row0028Part20
import Fujii.HardyHigh.Row0028Part21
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
  ⟨highNodesPart00, Row0028Part00.lo⟩,
  ⟨highNodesPart01, Row0028Part01.lo⟩,
  ⟨highNodesPart02, Row0028Part02.lo⟩,
  ⟨highNodesPart03, Row0028Part03.lo⟩,
  ⟨highNodesPart04, Row0028Part04.lo⟩,
  ⟨highNodesPart05, Row0028Part05.lo⟩,
  ⟨highNodesPart06, Row0028Part06.lo⟩,
  ⟨highNodesPart07, Row0028Part07.lo⟩,
  ⟨highNodesPart08, Row0028Part08.lo⟩,
  ⟨highNodesPart09, Row0028Part09.lo⟩,
  ⟨highNodesPart10, Row0028Part10.lo⟩,
  ⟨highNodesPart11, Row0028Part11.lo⟩,
  ⟨highNodesPart12, Row0028Part12.lo⟩,
  ⟨highNodesPart13, Row0028Part13.lo⟩,
  ⟨highNodesPart14, Row0028Part14.lo⟩,
  ⟨highNodesPart15, Row0028Part15.lo⟩,
  ⟨highNodesPart16, Row0028Part16.lo⟩,
  ⟨highNodesPart17, Row0028Part17.lo⟩,
  ⟨highNodesPart18, Row0028Part18.lo⟩,
  ⟨highNodesPart19, Row0028Part19.lo⟩,
  ⟨highNodesPart20, Row0028Part20.lo⟩,
  ⟨highNodesPart21, Row0028Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x3fb6f2b8698f6eefbeb17b91cc9fd968fd5002f455ce32a125326b5c31f86629980e81f9408b6815866ae44d294e8859bf4b205a2cb80f92bc799e7c95405e22b8d005dde89284859acd508f8dc0162c4452eac2553a456535376916b91ec2dc63ac30579c98f9dfc7d6bedfbecd66c13688c20c8e15cd06fda8a50004185314f8f1fafcc2a7e189e7c860a39210cdec87f0dc854264896ee31a060cb75bdefe661a8776dc5f0f8ec3a433f3146aa60558420783beec190c0f76ec51e1a6f8828afd65ba28a197df16748a4ced44a611d9575a8b5bda75ef64e24bae924c96360f91c5ab9693626edc8dfc8c401185ab20e5c370a5d2fd72a4515f3b14211c19b88777d68b71b4ee22f80c35d3e6663a957e1edbf9c0a6682f4aab68940cd1c45fbac76d1dc73ab75176e988598652b038da3dc31134a476a9bb8227d2b3354bd2868b29b33de779300175db76ecc02335d0249e07ead7eae207c99bcedca60a576e1f2e77ea09930eeafdb86f980a8e4570a4df549652f9743d1cd608b84d3455b5d6be291ce3b55c7ea0ac1e76a9b818b8c816189946c5b94c5f3f657290b47ae36cfc356cfebfe96e78c8817f90dcd5 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0028Part00.lo_sum,
    Row0028Part01.lo_sum,
    Row0028Part02.lo_sum,
    Row0028Part03.lo_sum,
    Row0028Part04.lo_sum,
    Row0028Part05.lo_sum,
    Row0028Part06.lo_sum,
    Row0028Part07.lo_sum,
    Row0028Part08.lo_sum,
    Row0028Part09.lo_sum,
    Row0028Part10.lo_sum,
    Row0028Part11.lo_sum,
    Row0028Part12.lo_sum,
    Row0028Part13.lo_sum,
    Row0028Part14.lo_sum,
    Row0028Part15.lo_sum,
    Row0028Part16.lo_sum,
    Row0028Part17.lo_sum,
    Row0028Part18.lo_sum,
    Row0028Part19.lo_sum,
    Row0028Part20.lo_sum,
    Row0028Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0028Part00.hi⟩,
  ⟨highNodesPart01, Row0028Part01.hi⟩,
  ⟨highNodesPart02, Row0028Part02.hi⟩,
  ⟨highNodesPart03, Row0028Part03.hi⟩,
  ⟨highNodesPart04, Row0028Part04.hi⟩,
  ⟨highNodesPart05, Row0028Part05.hi⟩,
  ⟨highNodesPart06, Row0028Part06.hi⟩,
  ⟨highNodesPart07, Row0028Part07.hi⟩,
  ⟨highNodesPart08, Row0028Part08.hi⟩,
  ⟨highNodesPart09, Row0028Part09.hi⟩,
  ⟨highNodesPart10, Row0028Part10.hi⟩,
  ⟨highNodesPart11, Row0028Part11.hi⟩,
  ⟨highNodesPart12, Row0028Part12.hi⟩,
  ⟨highNodesPart13, Row0028Part13.hi⟩,
  ⟨highNodesPart14, Row0028Part14.hi⟩,
  ⟨highNodesPart15, Row0028Part15.hi⟩,
  ⟨highNodesPart16, Row0028Part16.hi⟩,
  ⟨highNodesPart17, Row0028Part17.hi⟩,
  ⟨highNodesPart18, Row0028Part18.hi⟩,
  ⟨highNodesPart19, Row0028Part19.hi⟩,
  ⟨highNodesPart20, Row0028Part20.hi⟩,
  ⟨highNodesPart21, Row0028Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x3fb6f2b8698f6eefbeb17b91cc9fd968fd5002f455ce32a125326b5c31f86629980e81f9408b6815866ae44d294e8859bf4b205a2cb80f92bc799e7c95405e22b8d005dde89284859acd508f8dc0162c4452eac2553a456535376916b91ec2dc63ac30579c98f9dfc7d6bedfbecd66c13688c20c8e15cd06fda8a50004185314f8f1fafcc2a7e189e7c860a39210cdec87f0dc854264896ee31a060cb75bdefe661a8776dc5f0f8ec3a433f3146aa60558420783beec190c0f76ec51e1a6f8828afd65ba28a197df16748a4ced44a611d9575a8b5bda75ef64e24bae924c96360f91c5ab9693626edc8dfc8c401185ab20e5c370a5d2fd72a4515f3b14211c19b88777d68b71b4ee22f80c35d3e6663a957e1edbf9c0a6682f4aab68940cd1c45fbac76d1dc73ab75176e988598652b038da3dc31134a476a9bb8227d2b3354bd2868b29b33de779300175db76ecc02335d0249e07ead7eae207c99bcedca60a576e1f2e77ea09930eeafdb86f980a8e4570a4df549652f9743d1cd608b84d3455b5d6be291ce3b55c7ea0ac1e76a9b818b8c816189946c5b94c5f3f657290b47ae36cfc356cfebfe96e78c8817f90dcda (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0028Part00.hi_sum,
    Row0028Part01.hi_sum,
    Row0028Part02.hi_sum,
    Row0028Part03.hi_sum,
    Row0028Part04.hi_sum,
    Row0028Part05.hi_sum,
    Row0028Part06.hi_sum,
    Row0028Part07.hi_sum,
    Row0028Part08.hi_sum,
    Row0028Part09.hi_sum,
    Row0028Part10.hi_sum,
    Row0028Part11.hi_sum,
    Row0028Part12.hi_sum,
    Row0028Part13.hi_sum,
    Row0028Part14.hi_sum,
    Row0028Part15.hi_sum,
    Row0028Part16.hi_sum,
    Row0028Part17.hi_sum,
    Row0028Part18.hi_sum,
    Row0028Part19.hi_sum,
    Row0028Part20.hi_sum,
    Row0028Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (27 : Fin 1000) = true := by
  have hlo : (rowAt (27 : Fin 1000).val).lo = 0x3fb6f2b8698f6eefbeb17b91cc9fd968fd5002f455ce32a125326b5c31f86629980e81f9408b6815866ae44d294e8859bf4b205a2cb80f92bc799e7c95405e22b8d005dde89284859acd508f8dc0162c4452eac2553a456535376916b91ec2dc63ac30579c98f9dfc7d6bedfbecd66c13688c20c8e15cd06fda8a50004185314f8f1fafcc2a7e189e7c860a39210cdec87f0dc854264896ee31a060cb75bdefe661a8776dc5f0f8ec3a433f3146aa60558420783beec190c0f76ec51e1a6f8828afd65ba28a197df16748a4ced44a611d9575a8b5bda75ef64e24bae924c96360f91c5ab9693626edc8dfc8c401185ab20e5c370a5d2fd72a4515f3b14211c19b88777d68b71b4ee22f80c35d3e6663a957e1edbf9c0a6682f4aab68940cd1c45fbac76d1dc73ab75176e988598652b038da3dc31134a476a9bb8227d2b3354bd2868b29b33de779300175db76ecc02335d0249e07ead7eae207c99bcedca60a576e1f2e77ea09930eeafdb86f980a8e4570a4df549652f9743d1cd608b84d3455b5d6be291ce3b55c7ea0ac1e76a9b818b8c816189946c5b94c5f3f657290b47ae36cfc356cfebfe96e78c8817f90dcd5 := by decide +kernel
  have hden : bracketDen (focusAt (27 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x3fb6f2b8698f6eefbeb17b91cc9fd968fd5002f455ce32a125326b5c31f86629980e81f9408b6815866ae44d294e8859bf4b205a2cb80f92bc799e7c95405e22b8d005dde89284859acd508f8dc0162c4452eac2553a456535376916b91ec2dc63ac30579c98f9dfc7d6bedfbecd66c13688c20c8e15cd06fda8a50004185314f8f1fafcc2a7e189e7c860a39210cdec87f0dc854264896ee31a060cb75bdefe661a8776dc5f0f8ec3a433f3146aa60558420783beec190c0f76ec51e1a6f8828afd65ba28a197df16748a4ced44a611d9575a8b5bda75ef64e24bae924c96360f91c5ab9693626edc8dfc8c401185ab20e5c370a5d2fd72a4515f3b14211c19b88777d68b71b4ee22f80c35d3e6663a957e1edbf9c0a6682f4aab68940cd1c45fbac76d1dc73ab75176e988598652b038da3dc31134a476a9bb8227d2b3354bd2868b29b33de779300175db76ecc02335d0249e07ead7eae207c99bcedca60a576e1f2e77ea09930eeafdb86f980a8e4570a4df549652f9743d1cd608b84d3455b5d6be291ce3b55c7ea0ac1e76a9b818b8c816189946c5b94c5f3f657290b47ae36cfc356cfebfe96e78c8817f90dcd5 : ℤ) + 5 = 0x3fb6f2b8698f6eefbeb17b91cc9fd968fd5002f455ce32a125326b5c31f86629980e81f9408b6815866ae44d294e8859bf4b205a2cb80f92bc799e7c95405e22b8d005dde89284859acd508f8dc0162c4452eac2553a456535376916b91ec2dc63ac30579c98f9dfc7d6bedfbecd66c13688c20c8e15cd06fda8a50004185314f8f1fafcc2a7e189e7c860a39210cdec87f0dc854264896ee31a060cb75bdefe661a8776dc5f0f8ec3a433f3146aa60558420783beec190c0f76ec51e1a6f8828afd65ba28a197df16748a4ced44a611d9575a8b5bda75ef64e24bae924c96360f91c5ab9693626edc8dfc8c401185ab20e5c370a5d2fd72a4515f3b14211c19b88777d68b71b4ee22f80c35d3e6663a957e1edbf9c0a6682f4aab68940cd1c45fbac76d1dc73ab75176e988598652b038da3dc31134a476a9bb8227d2b3354bd2868b29b33de779300175db76ecc02335d0249e07ead7eae207c99bcedca60a576e1f2e77ea09930eeafdb86f980a8e4570a4df549652f9743d1cd608b84d3455b5d6be291ce3b55c7ea0ac1e76a9b818b8c816189946c5b94c5f3f657290b47ae36cfc356cfebfe96e78c8817f90dcda by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0028 :
    betaHardy (catalogLo (27 : Fin 1000)) * betaHardy (catalogHi (27 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
