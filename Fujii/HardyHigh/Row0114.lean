import Fujii.HardyHigh.Row0114Part00
import Fujii.HardyHigh.Row0114Part01
import Fujii.HardyHigh.Row0114Part02
import Fujii.HardyHigh.Row0114Part03
import Fujii.HardyHigh.Row0114Part04
import Fujii.HardyHigh.Row0114Part05
import Fujii.HardyHigh.Row0114Part06
import Fujii.HardyHigh.Row0114Part07
import Fujii.HardyHigh.Row0114Part08
import Fujii.HardyHigh.Row0114Part09
import Fujii.HardyHigh.Row0114Part10
import Fujii.HardyHigh.Row0114Part11
import Fujii.HardyHigh.Row0114Part12
import Fujii.HardyHigh.Row0114Part13
import Fujii.HardyHigh.Row0114Part14
import Fujii.HardyHigh.Row0114Part15
import Fujii.HardyHigh.Row0114Part16
import Fujii.HardyHigh.Row0114Part17
import Fujii.HardyHigh.Row0114Part18
import Fujii.HardyHigh.Row0114Part19
import Fujii.HardyHigh.Row0114Part20
import Fujii.HardyHigh.Row0114Part21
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
  ⟨highNodesPart00, Row0114Part00.lo⟩,
  ⟨highNodesPart01, Row0114Part01.lo⟩,
  ⟨highNodesPart02, Row0114Part02.lo⟩,
  ⟨highNodesPart03, Row0114Part03.lo⟩,
  ⟨highNodesPart04, Row0114Part04.lo⟩,
  ⟨highNodesPart05, Row0114Part05.lo⟩,
  ⟨highNodesPart06, Row0114Part06.lo⟩,
  ⟨highNodesPart07, Row0114Part07.lo⟩,
  ⟨highNodesPart08, Row0114Part08.lo⟩,
  ⟨highNodesPart09, Row0114Part09.lo⟩,
  ⟨highNodesPart10, Row0114Part10.lo⟩,
  ⟨highNodesPart11, Row0114Part11.lo⟩,
  ⟨highNodesPart12, Row0114Part12.lo⟩,
  ⟨highNodesPart13, Row0114Part13.lo⟩,
  ⟨highNodesPart14, Row0114Part14.lo⟩,
  ⟨highNodesPart15, Row0114Part15.lo⟩,
  ⟨highNodesPart16, Row0114Part16.lo⟩,
  ⟨highNodesPart17, Row0114Part17.lo⟩,
  ⟨highNodesPart18, Row0114Part18.lo⟩,
  ⟨highNodesPart19, Row0114Part19.lo⟩,
  ⟨highNodesPart20, Row0114Part20.lo⟩,
  ⟨highNodesPart21, Row0114Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xbc4578c9ca13a35f4e75a8f8ecb6f620e43740c8cb3940a935ddae9212dd29738691ec2da628112eac40d7a3de49c512b69f9172c8a38c8807c40c7525d97c65227e251f95f665e9b19fd246027ba890525a7425e2df9e71a01f12b44f3bb0a63f52e5e375d649f40a2f9b0fd42a86aa7c43f97937bef72d57f46bb148dc7c87161de69962e955a8ceebe2fb44eeff9167bbbadd5eb0b0056e6ac47ba035ee4dd031891b6154b13958ea5c80bcaab8cf7e48a9a32cba6abaddc44f9b37c91293ab164aaa2abe28bb50d617be659f4911a01c731bb9d15cdbf5518f78a888f9ab59af2455b029f7bf6257fda83da1ed2daa4f3503d28302e3ebfafe68aac0acaf6c33385e07b4cee89735c9672e8c7de7424ee634c6011e11d0b04c148871885f84451405229ef5d9b0f6c1a3817c7762f1fec395492e911595a021a4aebb5593b31524b96c784a0a4f94132f124c36e3115eb548494d7cfd541b5db8cc9432c7b86aad0d125a94be6ba6dfa70277590598dc5aac7b4f45235579085f5bb4948b3b0a35ee2d1ce09b742d422f5adc655776ae4830a2a06ca76b0bbf69383ba7610c10f7580b89e4cd67dcbbdab298bf7149 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0114Part00.lo_sum,
    Row0114Part01.lo_sum,
    Row0114Part02.lo_sum,
    Row0114Part03.lo_sum,
    Row0114Part04.lo_sum,
    Row0114Part05.lo_sum,
    Row0114Part06.lo_sum,
    Row0114Part07.lo_sum,
    Row0114Part08.lo_sum,
    Row0114Part09.lo_sum,
    Row0114Part10.lo_sum,
    Row0114Part11.lo_sum,
    Row0114Part12.lo_sum,
    Row0114Part13.lo_sum,
    Row0114Part14.lo_sum,
    Row0114Part15.lo_sum,
    Row0114Part16.lo_sum,
    Row0114Part17.lo_sum,
    Row0114Part18.lo_sum,
    Row0114Part19.lo_sum,
    Row0114Part20.lo_sum,
    Row0114Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0114Part00.hi⟩,
  ⟨highNodesPart01, Row0114Part01.hi⟩,
  ⟨highNodesPart02, Row0114Part02.hi⟩,
  ⟨highNodesPart03, Row0114Part03.hi⟩,
  ⟨highNodesPart04, Row0114Part04.hi⟩,
  ⟨highNodesPart05, Row0114Part05.hi⟩,
  ⟨highNodesPart06, Row0114Part06.hi⟩,
  ⟨highNodesPart07, Row0114Part07.hi⟩,
  ⟨highNodesPart08, Row0114Part08.hi⟩,
  ⟨highNodesPart09, Row0114Part09.hi⟩,
  ⟨highNodesPart10, Row0114Part10.hi⟩,
  ⟨highNodesPart11, Row0114Part11.hi⟩,
  ⟨highNodesPart12, Row0114Part12.hi⟩,
  ⟨highNodesPart13, Row0114Part13.hi⟩,
  ⟨highNodesPart14, Row0114Part14.hi⟩,
  ⟨highNodesPart15, Row0114Part15.hi⟩,
  ⟨highNodesPart16, Row0114Part16.hi⟩,
  ⟨highNodesPart17, Row0114Part17.hi⟩,
  ⟨highNodesPart18, Row0114Part18.hi⟩,
  ⟨highNodesPart19, Row0114Part19.hi⟩,
  ⟨highNodesPart20, Row0114Part20.hi⟩,
  ⟨highNodesPart21, Row0114Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xbc4578c9ca13a35f4e75a8f8ecb6f620e43740c8cb3940a935ddae9212dd29738691ec2da628112eac40d7a3de49c512b69f9172c8a38c8807c40c7525d97c65227e251f95f665e9b19fd246027ba890525a7425e2df9e71a01f12b44f3bb0a63f52e5e375d649f40a2f9b0fd42a86aa7c43f97937bef72d57f46bb148dc7c87161de69962e955a8ceebe2fb44eeff9167bbbadd5eb0b0056e6ac47ba035ee4dd031891b6154b13958ea5c80bcaab8cf7e48a9a32cba6abaddc44f9b37c91293ab164aaa2abe28bb50d617be659f4911a01c731bb9d15cdbf5518f78a888f9ab59af2455b029f7bf6257fda83da1ed2daa4f3503d28302e3ebfafe68aac0acaf6c33385e07b4cee89735c9672e8c7de7424ee634c6011e11d0b04c148871885f84451405229ef5d9b0f6c1a3817c7762f1fec395492e911595a021a4aebb5593b31524b96c784a0a4f94132f124c36e3115eb548494d7cfd541b5db8cc9432c7b86aad0d125a94be6ba6dfa70277590598dc5aac7b4f45235579085f5bb4948b3b0a35ee2d1ce09b742d422f5adc655776ae4830a2a06ca76b0bbf69383ba7610c10f7580b89e4cd67dcbbdab298bf714e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0114Part00.hi_sum,
    Row0114Part01.hi_sum,
    Row0114Part02.hi_sum,
    Row0114Part03.hi_sum,
    Row0114Part04.hi_sum,
    Row0114Part05.hi_sum,
    Row0114Part06.hi_sum,
    Row0114Part07.hi_sum,
    Row0114Part08.hi_sum,
    Row0114Part09.hi_sum,
    Row0114Part10.hi_sum,
    Row0114Part11.hi_sum,
    Row0114Part12.hi_sum,
    Row0114Part13.hi_sum,
    Row0114Part14.hi_sum,
    Row0114Part15.hi_sum,
    Row0114Part16.hi_sum,
    Row0114Part17.hi_sum,
    Row0114Part18.hi_sum,
    Row0114Part19.hi_sum,
    Row0114Part20.hi_sum,
    Row0114Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (113 : Fin 1000) = true := by
  have hlo : (rowAt (113 : Fin 1000).val).lo = 0xbc4578c9ca13a35f4e75a8f8ecb6f620e43740c8cb3940a935ddae9212dd29738691ec2da628112eac40d7a3de49c512b69f9172c8a38c8807c40c7525d97c65227e251f95f665e9b19fd246027ba890525a7425e2df9e71a01f12b44f3bb0a63f52e5e375d649f40a2f9b0fd42a86aa7c43f97937bef72d57f46bb148dc7c87161de69962e955a8ceebe2fb44eeff9167bbbadd5eb0b0056e6ac47ba035ee4dd031891b6154b13958ea5c80bcaab8cf7e48a9a32cba6abaddc44f9b37c91293ab164aaa2abe28bb50d617be659f4911a01c731bb9d15cdbf5518f78a888f9ab59af2455b029f7bf6257fda83da1ed2daa4f3503d28302e3ebfafe68aac0acaf6c33385e07b4cee89735c9672e8c7de7424ee634c6011e11d0b04c148871885f84451405229ef5d9b0f6c1a3817c7762f1fec395492e911595a021a4aebb5593b31524b96c784a0a4f94132f124c36e3115eb548494d7cfd541b5db8cc9432c7b86aad0d125a94be6ba6dfa70277590598dc5aac7b4f45235579085f5bb4948b3b0a35ee2d1ce09b742d422f5adc655776ae4830a2a06ca76b0bbf69383ba7610c10f7580b89e4cd67dcbbdab298bf7149 := by decide +kernel
  have hden : bracketDen (focusAt (113 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xbc4578c9ca13a35f4e75a8f8ecb6f620e43740c8cb3940a935ddae9212dd29738691ec2da628112eac40d7a3de49c512b69f9172c8a38c8807c40c7525d97c65227e251f95f665e9b19fd246027ba890525a7425e2df9e71a01f12b44f3bb0a63f52e5e375d649f40a2f9b0fd42a86aa7c43f97937bef72d57f46bb148dc7c87161de69962e955a8ceebe2fb44eeff9167bbbadd5eb0b0056e6ac47ba035ee4dd031891b6154b13958ea5c80bcaab8cf7e48a9a32cba6abaddc44f9b37c91293ab164aaa2abe28bb50d617be659f4911a01c731bb9d15cdbf5518f78a888f9ab59af2455b029f7bf6257fda83da1ed2daa4f3503d28302e3ebfafe68aac0acaf6c33385e07b4cee89735c9672e8c7de7424ee634c6011e11d0b04c148871885f84451405229ef5d9b0f6c1a3817c7762f1fec395492e911595a021a4aebb5593b31524b96c784a0a4f94132f124c36e3115eb548494d7cfd541b5db8cc9432c7b86aad0d125a94be6ba6dfa70277590598dc5aac7b4f45235579085f5bb4948b3b0a35ee2d1ce09b742d422f5adc655776ae4830a2a06ca76b0bbf69383ba7610c10f7580b89e4cd67dcbbdab298bf7149 : ℤ) + 5 = 0xbc4578c9ca13a35f4e75a8f8ecb6f620e43740c8cb3940a935ddae9212dd29738691ec2da628112eac40d7a3de49c512b69f9172c8a38c8807c40c7525d97c65227e251f95f665e9b19fd246027ba890525a7425e2df9e71a01f12b44f3bb0a63f52e5e375d649f40a2f9b0fd42a86aa7c43f97937bef72d57f46bb148dc7c87161de69962e955a8ceebe2fb44eeff9167bbbadd5eb0b0056e6ac47ba035ee4dd031891b6154b13958ea5c80bcaab8cf7e48a9a32cba6abaddc44f9b37c91293ab164aaa2abe28bb50d617be659f4911a01c731bb9d15cdbf5518f78a888f9ab59af2455b029f7bf6257fda83da1ed2daa4f3503d28302e3ebfafe68aac0acaf6c33385e07b4cee89735c9672e8c7de7424ee634c6011e11d0b04c148871885f84451405229ef5d9b0f6c1a3817c7762f1fec395492e911595a021a4aebb5593b31524b96c784a0a4f94132f124c36e3115eb548494d7cfd541b5db8cc9432c7b86aad0d125a94be6ba6dfa70277590598dc5aac7b4f45235579085f5bb4948b3b0a35ee2d1ce09b742d422f5adc655776ae4830a2a06ca76b0bbf69383ba7610c10f7580b89e4cd67dcbbdab298bf714e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0114 :
    betaHardy (catalogLo (113 : Fin 1000)) * betaHardy (catalogHi (113 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
