import Fujii.HardyHigh.Row0098Part00
import Fujii.HardyHigh.Row0098Part01
import Fujii.HardyHigh.Row0098Part02
import Fujii.HardyHigh.Row0098Part03
import Fujii.HardyHigh.Row0098Part04
import Fujii.HardyHigh.Row0098Part05
import Fujii.HardyHigh.Row0098Part06
import Fujii.HardyHigh.Row0098Part07
import Fujii.HardyHigh.Row0098Part08
import Fujii.HardyHigh.Row0098Part09
import Fujii.HardyHigh.Row0098Part10
import Fujii.HardyHigh.Row0098Part11
import Fujii.HardyHigh.Row0098Part12
import Fujii.HardyHigh.Row0098Part13
import Fujii.HardyHigh.Row0098Part14
import Fujii.HardyHigh.Row0098Part15
import Fujii.HardyHigh.Row0098Part16
import Fujii.HardyHigh.Row0098Part17
import Fujii.HardyHigh.Row0098Part18
import Fujii.HardyHigh.Row0098Part19
import Fujii.HardyHigh.Row0098Part20
import Fujii.HardyHigh.Row0098Part21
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
  ⟨highNodesPart00, Row0098Part00.lo⟩,
  ⟨highNodesPart01, Row0098Part01.lo⟩,
  ⟨highNodesPart02, Row0098Part02.lo⟩,
  ⟨highNodesPart03, Row0098Part03.lo⟩,
  ⟨highNodesPart04, Row0098Part04.lo⟩,
  ⟨highNodesPart05, Row0098Part05.lo⟩,
  ⟨highNodesPart06, Row0098Part06.lo⟩,
  ⟨highNodesPart07, Row0098Part07.lo⟩,
  ⟨highNodesPart08, Row0098Part08.lo⟩,
  ⟨highNodesPart09, Row0098Part09.lo⟩,
  ⟨highNodesPart10, Row0098Part10.lo⟩,
  ⟨highNodesPart11, Row0098Part11.lo⟩,
  ⟨highNodesPart12, Row0098Part12.lo⟩,
  ⟨highNodesPart13, Row0098Part13.lo⟩,
  ⟨highNodesPart14, Row0098Part14.lo⟩,
  ⟨highNodesPart15, Row0098Part15.lo⟩,
  ⟨highNodesPart16, Row0098Part16.lo⟩,
  ⟨highNodesPart17, Row0098Part17.lo⟩,
  ⟨highNodesPart18, Row0098Part18.lo⟩,
  ⟨highNodesPart19, Row0098Part19.lo⟩,
  ⟨highNodesPart20, Row0098Part20.lo⟩,
  ⟨highNodesPart21, Row0098Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xa6c0fe39a874d337e2c5b8b6ee3389d1252431ac1081fea69164f43d78a62534676d8c6cdadeec0a69890f9e00b0660b2d9d4b302cb2ff1f2ada628adf7cf423c264b59f8b3ed9e3db5d5ee27b3f1d91cda38d76204e55f7d1ee2175ebf5074a76aca4662f9ef38562f0696ab79bd5710acc8ab5f8bdec87a549c76e1ce503a4f1ad722674e2485c156665192bd25276d6092c0e20d95c3921ffec8ce2aa09dec74e85523c8c64657692689989668c3f634fcc881e9f991f316cf8d67192a88f1dfbaac0c7dc9ed3fcb4c9a2fb773c94576e492e249a1ab564252076f05ad68d4fc9d760ff700c2c94e746b0096cf7c79a7165b9f56845ace8dcb14bf30276ff634628a3719859bec708bed6c193d9918708af2618068d538850a82257deb468d57a3e96e2e3e05bcbc58d372a10a0746a9b0766e6631c022a6866966cad661507d6ce71e2eb30354bf769bcaf219353c67dd6c94666aa0db0ce515cd781254c3c9677a12325b86ff129de650578e41d46ecf8458ba8592b0965a931f35968aae5f3f1003acb5ebbffc81c9d1948af67688732fe95d2c73b3450544ff84e5cf4505d1873911824896afd9a6245aae393d9 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0098Part00.lo_sum,
    Row0098Part01.lo_sum,
    Row0098Part02.lo_sum,
    Row0098Part03.lo_sum,
    Row0098Part04.lo_sum,
    Row0098Part05.lo_sum,
    Row0098Part06.lo_sum,
    Row0098Part07.lo_sum,
    Row0098Part08.lo_sum,
    Row0098Part09.lo_sum,
    Row0098Part10.lo_sum,
    Row0098Part11.lo_sum,
    Row0098Part12.lo_sum,
    Row0098Part13.lo_sum,
    Row0098Part14.lo_sum,
    Row0098Part15.lo_sum,
    Row0098Part16.lo_sum,
    Row0098Part17.lo_sum,
    Row0098Part18.lo_sum,
    Row0098Part19.lo_sum,
    Row0098Part20.lo_sum,
    Row0098Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0098Part00.hi⟩,
  ⟨highNodesPart01, Row0098Part01.hi⟩,
  ⟨highNodesPart02, Row0098Part02.hi⟩,
  ⟨highNodesPart03, Row0098Part03.hi⟩,
  ⟨highNodesPart04, Row0098Part04.hi⟩,
  ⟨highNodesPart05, Row0098Part05.hi⟩,
  ⟨highNodesPart06, Row0098Part06.hi⟩,
  ⟨highNodesPart07, Row0098Part07.hi⟩,
  ⟨highNodesPart08, Row0098Part08.hi⟩,
  ⟨highNodesPart09, Row0098Part09.hi⟩,
  ⟨highNodesPart10, Row0098Part10.hi⟩,
  ⟨highNodesPart11, Row0098Part11.hi⟩,
  ⟨highNodesPart12, Row0098Part12.hi⟩,
  ⟨highNodesPart13, Row0098Part13.hi⟩,
  ⟨highNodesPart14, Row0098Part14.hi⟩,
  ⟨highNodesPart15, Row0098Part15.hi⟩,
  ⟨highNodesPart16, Row0098Part16.hi⟩,
  ⟨highNodesPart17, Row0098Part17.hi⟩,
  ⟨highNodesPart18, Row0098Part18.hi⟩,
  ⟨highNodesPart19, Row0098Part19.hi⟩,
  ⟨highNodesPart20, Row0098Part20.hi⟩,
  ⟨highNodesPart21, Row0098Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xa6c0fe39a874d337e2c5b8b6ee3389d1252431ac1081fea69164f43d78a62534676d8c6cdadeec0a69890f9e00b0660b2d9d4b302cb2ff1f2ada628adf7cf423c264b59f8b3ed9e3db5d5ee27b3f1d91cda38d76204e55f7d1ee2175ebf5074a76aca4662f9ef38562f0696ab79bd5710acc8ab5f8bdec87a549c76e1ce503a4f1ad722674e2485c156665192bd25276d6092c0e20d95c3921ffec8ce2aa09dec74e85523c8c64657692689989668c3f634fcc881e9f991f316cf8d67192a88f1dfbaac0c7dc9ed3fcb4c9a2fb773c94576e492e249a1ab564252076f05ad68d4fc9d760ff700c2c94e746b0096cf7c79a7165b9f56845ace8dcb14bf30276ff634628a3719859bec708bed6c193d9918708af2618068d538850a82257deb468d57a3e96e2e3e05bcbc58d372a10a0746a9b0766e6631c022a6866966cad661507d6ce71e2eb30354bf769bcaf219353c67dd6c94666aa0db0ce515cd781254c3c9677a12325b86ff129de650578e41d46ecf8458ba8592b0965a931f35968aae5f3f1003acb5ebbffc81c9d1948af67688732fe95d2c73b3450544ff84e5cf4505d1873911824896afd9a6245aae393de (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0098Part00.hi_sum,
    Row0098Part01.hi_sum,
    Row0098Part02.hi_sum,
    Row0098Part03.hi_sum,
    Row0098Part04.hi_sum,
    Row0098Part05.hi_sum,
    Row0098Part06.hi_sum,
    Row0098Part07.hi_sum,
    Row0098Part08.hi_sum,
    Row0098Part09.hi_sum,
    Row0098Part10.hi_sum,
    Row0098Part11.hi_sum,
    Row0098Part12.hi_sum,
    Row0098Part13.hi_sum,
    Row0098Part14.hi_sum,
    Row0098Part15.hi_sum,
    Row0098Part16.hi_sum,
    Row0098Part17.hi_sum,
    Row0098Part18.hi_sum,
    Row0098Part19.hi_sum,
    Row0098Part20.hi_sum,
    Row0098Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (97 : Fin 1000) = true := by
  have hlo : (rowAt (97 : Fin 1000).val).lo = 0xa6c0fe39a874d337e2c5b8b6ee3389d1252431ac1081fea69164f43d78a62534676d8c6cdadeec0a69890f9e00b0660b2d9d4b302cb2ff1f2ada628adf7cf423c264b59f8b3ed9e3db5d5ee27b3f1d91cda38d76204e55f7d1ee2175ebf5074a76aca4662f9ef38562f0696ab79bd5710acc8ab5f8bdec87a549c76e1ce503a4f1ad722674e2485c156665192bd25276d6092c0e20d95c3921ffec8ce2aa09dec74e85523c8c64657692689989668c3f634fcc881e9f991f316cf8d67192a88f1dfbaac0c7dc9ed3fcb4c9a2fb773c94576e492e249a1ab564252076f05ad68d4fc9d760ff700c2c94e746b0096cf7c79a7165b9f56845ace8dcb14bf30276ff634628a3719859bec708bed6c193d9918708af2618068d538850a82257deb468d57a3e96e2e3e05bcbc58d372a10a0746a9b0766e6631c022a6866966cad661507d6ce71e2eb30354bf769bcaf219353c67dd6c94666aa0db0ce515cd781254c3c9677a12325b86ff129de650578e41d46ecf8458ba8592b0965a931f35968aae5f3f1003acb5ebbffc81c9d1948af67688732fe95d2c73b3450544ff84e5cf4505d1873911824896afd9a6245aae393d9 := by decide +kernel
  have hden : bracketDen (focusAt (97 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xa6c0fe39a874d337e2c5b8b6ee3389d1252431ac1081fea69164f43d78a62534676d8c6cdadeec0a69890f9e00b0660b2d9d4b302cb2ff1f2ada628adf7cf423c264b59f8b3ed9e3db5d5ee27b3f1d91cda38d76204e55f7d1ee2175ebf5074a76aca4662f9ef38562f0696ab79bd5710acc8ab5f8bdec87a549c76e1ce503a4f1ad722674e2485c156665192bd25276d6092c0e20d95c3921ffec8ce2aa09dec74e85523c8c64657692689989668c3f634fcc881e9f991f316cf8d67192a88f1dfbaac0c7dc9ed3fcb4c9a2fb773c94576e492e249a1ab564252076f05ad68d4fc9d760ff700c2c94e746b0096cf7c79a7165b9f56845ace8dcb14bf30276ff634628a3719859bec708bed6c193d9918708af2618068d538850a82257deb468d57a3e96e2e3e05bcbc58d372a10a0746a9b0766e6631c022a6866966cad661507d6ce71e2eb30354bf769bcaf219353c67dd6c94666aa0db0ce515cd781254c3c9677a12325b86ff129de650578e41d46ecf8458ba8592b0965a931f35968aae5f3f1003acb5ebbffc81c9d1948af67688732fe95d2c73b3450544ff84e5cf4505d1873911824896afd9a6245aae393d9 : ℤ) + 5 = 0xa6c0fe39a874d337e2c5b8b6ee3389d1252431ac1081fea69164f43d78a62534676d8c6cdadeec0a69890f9e00b0660b2d9d4b302cb2ff1f2ada628adf7cf423c264b59f8b3ed9e3db5d5ee27b3f1d91cda38d76204e55f7d1ee2175ebf5074a76aca4662f9ef38562f0696ab79bd5710acc8ab5f8bdec87a549c76e1ce503a4f1ad722674e2485c156665192bd25276d6092c0e20d95c3921ffec8ce2aa09dec74e85523c8c64657692689989668c3f634fcc881e9f991f316cf8d67192a88f1dfbaac0c7dc9ed3fcb4c9a2fb773c94576e492e249a1ab564252076f05ad68d4fc9d760ff700c2c94e746b0096cf7c79a7165b9f56845ace8dcb14bf30276ff634628a3719859bec708bed6c193d9918708af2618068d538850a82257deb468d57a3e96e2e3e05bcbc58d372a10a0746a9b0766e6631c022a6866966cad661507d6ce71e2eb30354bf769bcaf219353c67dd6c94666aa0db0ce515cd781254c3c9677a12325b86ff129de650578e41d46ecf8458ba8592b0965a931f35968aae5f3f1003acb5ebbffc81c9d1948af67688732fe95d2c73b3450544ff84e5cf4505d1873911824896afd9a6245aae393de by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0098 :
    betaHardy (catalogLo (97 : Fin 1000)) * betaHardy (catalogHi (97 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
