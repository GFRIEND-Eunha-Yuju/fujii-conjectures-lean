import Fujii.HardyHigh.Row0055Part00
import Fujii.HardyHigh.Row0055Part01
import Fujii.HardyHigh.Row0055Part02
import Fujii.HardyHigh.Row0055Part03
import Fujii.HardyHigh.Row0055Part04
import Fujii.HardyHigh.Row0055Part05
import Fujii.HardyHigh.Row0055Part06
import Fujii.HardyHigh.Row0055Part07
import Fujii.HardyHigh.Row0055Part08
import Fujii.HardyHigh.Row0055Part09
import Fujii.HardyHigh.Row0055Part10
import Fujii.HardyHigh.Row0055Part11
import Fujii.HardyHigh.Row0055Part12
import Fujii.HardyHigh.Row0055Part13
import Fujii.HardyHigh.Row0055Part14
import Fujii.HardyHigh.Row0055Part15
import Fujii.HardyHigh.Row0055Part16
import Fujii.HardyHigh.Row0055Part17
import Fujii.HardyHigh.Row0055Part18
import Fujii.HardyHigh.Row0055Part19
import Fujii.HardyHigh.Row0055Part20
import Fujii.HardyHigh.Row0055Part21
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
  ⟨highNodesPart00, Row0055Part00.lo⟩,
  ⟨highNodesPart01, Row0055Part01.lo⟩,
  ⟨highNodesPart02, Row0055Part02.lo⟩,
  ⟨highNodesPart03, Row0055Part03.lo⟩,
  ⟨highNodesPart04, Row0055Part04.lo⟩,
  ⟨highNodesPart05, Row0055Part05.lo⟩,
  ⟨highNodesPart06, Row0055Part06.lo⟩,
  ⟨highNodesPart07, Row0055Part07.lo⟩,
  ⟨highNodesPart08, Row0055Part08.lo⟩,
  ⟨highNodesPart09, Row0055Part09.lo⟩,
  ⟨highNodesPart10, Row0055Part10.lo⟩,
  ⟨highNodesPart11, Row0055Part11.lo⟩,
  ⟨highNodesPart12, Row0055Part12.lo⟩,
  ⟨highNodesPart13, Row0055Part13.lo⟩,
  ⟨highNodesPart14, Row0055Part14.lo⟩,
  ⟨highNodesPart15, Row0055Part15.lo⟩,
  ⟨highNodesPart16, Row0055Part16.lo⟩,
  ⟨highNodesPart17, Row0055Part17.lo⟩,
  ⟨highNodesPart18, Row0055Part18.lo⟩,
  ⟨highNodesPart19, Row0055Part19.lo⟩,
  ⟨highNodesPart20, Row0055Part20.lo⟩,
  ⟨highNodesPart21, Row0055Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6ab1c80f1e1f9ca0b0e7a71b16588fa5edfe08d650a663936d94ab05d04a4655b109393eb230b134097fa98cf31d16bca6d33fba2043a104ad403ca9ee87dcddc6c014d4ae2a7a567f8a932332244063ef84ad5ca7af40347c74b032547c2bb3eed145c2e96ea44d85387f278546319704f853d80dd914f7e9363199adf79da9ce20bbc22dcaf5375d1c44fc0a7114af7633b0cd030d979c61af8fd076937e4bc7185c8ba6964cfbc9ec2eb5b61543459c9a547459b02bc921d60d228c4cd053ab68cbecd74636c2b947ad5e4283ac9a285b73e52e8e1168c285af73c5d1e4f5f4120b878e469e2185461b12479fe1a45dc63ec999774eccbf49a1e64906f6368dc7d9c6f2c3099d2156c28a1094d167cd72e1f5510f4bf6c8da820334fe5023ee8ae3e66af39181fc8a541b08787facf1369624ad8e5903613b6fa9874a110180df8e0fb998394b97e222162b635f02f8c772db7538433614909f7dfc5b1cbe38d10fc6a69feb81c7069524771db4091b4d3dd6c2e3197744558fb4f67ea29b634eed4012813d0244e7d7853f9b6c168b86a0881405842436b1370c5176374c38f21c7cfbbde5e99cbcd455c5eef63afe (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0055Part00.lo_sum,
    Row0055Part01.lo_sum,
    Row0055Part02.lo_sum,
    Row0055Part03.lo_sum,
    Row0055Part04.lo_sum,
    Row0055Part05.lo_sum,
    Row0055Part06.lo_sum,
    Row0055Part07.lo_sum,
    Row0055Part08.lo_sum,
    Row0055Part09.lo_sum,
    Row0055Part10.lo_sum,
    Row0055Part11.lo_sum,
    Row0055Part12.lo_sum,
    Row0055Part13.lo_sum,
    Row0055Part14.lo_sum,
    Row0055Part15.lo_sum,
    Row0055Part16.lo_sum,
    Row0055Part17.lo_sum,
    Row0055Part18.lo_sum,
    Row0055Part19.lo_sum,
    Row0055Part20.lo_sum,
    Row0055Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0055Part00.hi⟩,
  ⟨highNodesPart01, Row0055Part01.hi⟩,
  ⟨highNodesPart02, Row0055Part02.hi⟩,
  ⟨highNodesPart03, Row0055Part03.hi⟩,
  ⟨highNodesPart04, Row0055Part04.hi⟩,
  ⟨highNodesPart05, Row0055Part05.hi⟩,
  ⟨highNodesPart06, Row0055Part06.hi⟩,
  ⟨highNodesPart07, Row0055Part07.hi⟩,
  ⟨highNodesPart08, Row0055Part08.hi⟩,
  ⟨highNodesPart09, Row0055Part09.hi⟩,
  ⟨highNodesPart10, Row0055Part10.hi⟩,
  ⟨highNodesPart11, Row0055Part11.hi⟩,
  ⟨highNodesPart12, Row0055Part12.hi⟩,
  ⟨highNodesPart13, Row0055Part13.hi⟩,
  ⟨highNodesPart14, Row0055Part14.hi⟩,
  ⟨highNodesPart15, Row0055Part15.hi⟩,
  ⟨highNodesPart16, Row0055Part16.hi⟩,
  ⟨highNodesPart17, Row0055Part17.hi⟩,
  ⟨highNodesPart18, Row0055Part18.hi⟩,
  ⟨highNodesPart19, Row0055Part19.hi⟩,
  ⟨highNodesPart20, Row0055Part20.hi⟩,
  ⟨highNodesPart21, Row0055Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6ab1c80f1e1f9ca0b0e7a71b16588fa5edfe08d650a663936d94ab05d04a4655b109393eb230b134097fa98cf31d16bca6d33fba2043a104ad403ca9ee87dcddc6c014d4ae2a7a567f8a932332244063ef84ad5ca7af40347c74b032547c2bb3eed145c2e96ea44d85387f278546319704f853d80dd914f7e9363199adf79da9ce20bbc22dcaf5375d1c44fc0a7114af7633b0cd030d979c61af8fd076937e4bc7185c8ba6964cfbc9ec2eb5b61543459c9a547459b02bc921d60d228c4cd053ab68cbecd74636c2b947ad5e4283ac9a285b73e52e8e1168c285af73c5d1e4f5f4120b878e469e2185461b12479fe1a45dc63ec999774eccbf49a1e64906f6368dc7d9c6f2c3099d2156c28a1094d167cd72e1f5510f4bf6c8da820334fe5023ee8ae3e66af39181fc8a541b08787facf1369624ad8e5903613b6fa9874a110180df8e0fb998394b97e222162b635f02f8c772db7538433614909f7dfc5b1cbe38d10fc6a69feb81c7069524771db4091b4d3dd6c2e3197744558fb4f67ea29b634eed4012813d0244e7d7853f9b6c168b86a0881405842436b1370c5176374c38f21c7cfbbde5e99cbcd455c5eef63b03 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0055Part00.hi_sum,
    Row0055Part01.hi_sum,
    Row0055Part02.hi_sum,
    Row0055Part03.hi_sum,
    Row0055Part04.hi_sum,
    Row0055Part05.hi_sum,
    Row0055Part06.hi_sum,
    Row0055Part07.hi_sum,
    Row0055Part08.hi_sum,
    Row0055Part09.hi_sum,
    Row0055Part10.hi_sum,
    Row0055Part11.hi_sum,
    Row0055Part12.hi_sum,
    Row0055Part13.hi_sum,
    Row0055Part14.hi_sum,
    Row0055Part15.hi_sum,
    Row0055Part16.hi_sum,
    Row0055Part17.hi_sum,
    Row0055Part18.hi_sum,
    Row0055Part19.hi_sum,
    Row0055Part20.hi_sum,
    Row0055Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (54 : Fin 1000) = true := by
  have hlo : (rowAt (54 : Fin 1000).val).lo = 0x6ab1c80f1e1f9ca0b0e7a71b16588fa5edfe08d650a663936d94ab05d04a4655b109393eb230b134097fa98cf31d16bca6d33fba2043a104ad403ca9ee87dcddc6c014d4ae2a7a567f8a932332244063ef84ad5ca7af40347c74b032547c2bb3eed145c2e96ea44d85387f278546319704f853d80dd914f7e9363199adf79da9ce20bbc22dcaf5375d1c44fc0a7114af7633b0cd030d979c61af8fd076937e4bc7185c8ba6964cfbc9ec2eb5b61543459c9a547459b02bc921d60d228c4cd053ab68cbecd74636c2b947ad5e4283ac9a285b73e52e8e1168c285af73c5d1e4f5f4120b878e469e2185461b12479fe1a45dc63ec999774eccbf49a1e64906f6368dc7d9c6f2c3099d2156c28a1094d167cd72e1f5510f4bf6c8da820334fe5023ee8ae3e66af39181fc8a541b08787facf1369624ad8e5903613b6fa9874a110180df8e0fb998394b97e222162b635f02f8c772db7538433614909f7dfc5b1cbe38d10fc6a69feb81c7069524771db4091b4d3dd6c2e3197744558fb4f67ea29b634eed4012813d0244e7d7853f9b6c168b86a0881405842436b1370c5176374c38f21c7cfbbde5e99cbcd455c5eef63afe := by decide +kernel
  have hden : bracketDen (focusAt (54 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6ab1c80f1e1f9ca0b0e7a71b16588fa5edfe08d650a663936d94ab05d04a4655b109393eb230b134097fa98cf31d16bca6d33fba2043a104ad403ca9ee87dcddc6c014d4ae2a7a567f8a932332244063ef84ad5ca7af40347c74b032547c2bb3eed145c2e96ea44d85387f278546319704f853d80dd914f7e9363199adf79da9ce20bbc22dcaf5375d1c44fc0a7114af7633b0cd030d979c61af8fd076937e4bc7185c8ba6964cfbc9ec2eb5b61543459c9a547459b02bc921d60d228c4cd053ab68cbecd74636c2b947ad5e4283ac9a285b73e52e8e1168c285af73c5d1e4f5f4120b878e469e2185461b12479fe1a45dc63ec999774eccbf49a1e64906f6368dc7d9c6f2c3099d2156c28a1094d167cd72e1f5510f4bf6c8da820334fe5023ee8ae3e66af39181fc8a541b08787facf1369624ad8e5903613b6fa9874a110180df8e0fb998394b97e222162b635f02f8c772db7538433614909f7dfc5b1cbe38d10fc6a69feb81c7069524771db4091b4d3dd6c2e3197744558fb4f67ea29b634eed4012813d0244e7d7853f9b6c168b86a0881405842436b1370c5176374c38f21c7cfbbde5e99cbcd455c5eef63afe : ℤ) + 5 = 0x6ab1c80f1e1f9ca0b0e7a71b16588fa5edfe08d650a663936d94ab05d04a4655b109393eb230b134097fa98cf31d16bca6d33fba2043a104ad403ca9ee87dcddc6c014d4ae2a7a567f8a932332244063ef84ad5ca7af40347c74b032547c2bb3eed145c2e96ea44d85387f278546319704f853d80dd914f7e9363199adf79da9ce20bbc22dcaf5375d1c44fc0a7114af7633b0cd030d979c61af8fd076937e4bc7185c8ba6964cfbc9ec2eb5b61543459c9a547459b02bc921d60d228c4cd053ab68cbecd74636c2b947ad5e4283ac9a285b73e52e8e1168c285af73c5d1e4f5f4120b878e469e2185461b12479fe1a45dc63ec999774eccbf49a1e64906f6368dc7d9c6f2c3099d2156c28a1094d167cd72e1f5510f4bf6c8da820334fe5023ee8ae3e66af39181fc8a541b08787facf1369624ad8e5903613b6fa9874a110180df8e0fb998394b97e222162b635f02f8c772db7538433614909f7dfc5b1cbe38d10fc6a69feb81c7069524771db4091b4d3dd6c2e3197744558fb4f67ea29b634eed4012813d0244e7d7853f9b6c168b86a0881405842436b1370c5176374c38f21c7cfbbde5e99cbcd455c5eef63b03 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0055 :
    betaHardy (catalogLo (54 : Fin 1000)) * betaHardy (catalogHi (54 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
