import Fujii.HardyHigh.Row0106Part00
import Fujii.HardyHigh.Row0106Part01
import Fujii.HardyHigh.Row0106Part02
import Fujii.HardyHigh.Row0106Part03
import Fujii.HardyHigh.Row0106Part04
import Fujii.HardyHigh.Row0106Part05
import Fujii.HardyHigh.Row0106Part06
import Fujii.HardyHigh.Row0106Part07
import Fujii.HardyHigh.Row0106Part08
import Fujii.HardyHigh.Row0106Part09
import Fujii.HardyHigh.Row0106Part10
import Fujii.HardyHigh.Row0106Part11
import Fujii.HardyHigh.Row0106Part12
import Fujii.HardyHigh.Row0106Part13
import Fujii.HardyHigh.Row0106Part14
import Fujii.HardyHigh.Row0106Part15
import Fujii.HardyHigh.Row0106Part16
import Fujii.HardyHigh.Row0106Part17
import Fujii.HardyHigh.Row0106Part18
import Fujii.HardyHigh.Row0106Part19
import Fujii.HardyHigh.Row0106Part20
import Fujii.HardyHigh.Row0106Part21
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
  ⟨highNodesPart00, Row0106Part00.lo⟩,
  ⟨highNodesPart01, Row0106Part01.lo⟩,
  ⟨highNodesPart02, Row0106Part02.lo⟩,
  ⟨highNodesPart03, Row0106Part03.lo⟩,
  ⟨highNodesPart04, Row0106Part04.lo⟩,
  ⟨highNodesPart05, Row0106Part05.lo⟩,
  ⟨highNodesPart06, Row0106Part06.lo⟩,
  ⟨highNodesPart07, Row0106Part07.lo⟩,
  ⟨highNodesPart08, Row0106Part08.lo⟩,
  ⟨highNodesPart09, Row0106Part09.lo⟩,
  ⟨highNodesPart10, Row0106Part10.lo⟩,
  ⟨highNodesPart11, Row0106Part11.lo⟩,
  ⟨highNodesPart12, Row0106Part12.lo⟩,
  ⟨highNodesPart13, Row0106Part13.lo⟩,
  ⟨highNodesPart14, Row0106Part14.lo⟩,
  ⟨highNodesPart15, Row0106Part15.lo⟩,
  ⟨highNodesPart16, Row0106Part16.lo⟩,
  ⟨highNodesPart17, Row0106Part17.lo⟩,
  ⟨highNodesPart18, Row0106Part18.lo⟩,
  ⟨highNodesPart19, Row0106Part19.lo⟩,
  ⟨highNodesPart20, Row0106Part20.lo⟩,
  ⟨highNodesPart21, Row0106Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb1b382aad3569caddf59cdd0f15e0ceb9a77039da631d190174e8980418c4b4049c546b42004046ecbeef3967b8e114d11bdc6dd908bee72abe2a324fbe670ef70c1e57811236ff7b8af743c4810269214ba269466275abfd9d1770758f0d226671a95cccf251084345e342c7190f7c59939aa8907b7536ad1100a94ae727d96a4246e26639972b3d120c64344aa3f136b2de067d8c6b48c35bcb0246b306be3c69e6c1b5dac901b8bbc5cd0ca53b3ce8d8ceff509e4341f92fcf04a9b9b91be661383c9f198fe5b2f62d99c29ff47baec1bb5ed2bfcbb09e0463bdbfd89f680594e06c27023198b64d03ab9164455735c629d40e0146bd3e0e1e2a115f130694bec833247a525e7d7fcbd5d82520deca8788b2a33d9a2798df227e3afc2bb56ab73b784a3f8bb3aab45e2fa232b9fa332f783e386725a5360334de3ce5c597dbdc1db8ff1a2ff40df4a27353eb824c1266483287af9fb3aa0b87483619c292ffd3ae7c84c94ee4fe96a38de331e9d1f0439bd92812c1b456513fedc19c5dac9d5808ee8e2bfa8b7238629b54a0c7174a7385695a66e403c2756b003587fa0eb7e1c30b473f7aafad957df033ed0570a37 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0106Part00.lo_sum,
    Row0106Part01.lo_sum,
    Row0106Part02.lo_sum,
    Row0106Part03.lo_sum,
    Row0106Part04.lo_sum,
    Row0106Part05.lo_sum,
    Row0106Part06.lo_sum,
    Row0106Part07.lo_sum,
    Row0106Part08.lo_sum,
    Row0106Part09.lo_sum,
    Row0106Part10.lo_sum,
    Row0106Part11.lo_sum,
    Row0106Part12.lo_sum,
    Row0106Part13.lo_sum,
    Row0106Part14.lo_sum,
    Row0106Part15.lo_sum,
    Row0106Part16.lo_sum,
    Row0106Part17.lo_sum,
    Row0106Part18.lo_sum,
    Row0106Part19.lo_sum,
    Row0106Part20.lo_sum,
    Row0106Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0106Part00.hi⟩,
  ⟨highNodesPart01, Row0106Part01.hi⟩,
  ⟨highNodesPart02, Row0106Part02.hi⟩,
  ⟨highNodesPart03, Row0106Part03.hi⟩,
  ⟨highNodesPart04, Row0106Part04.hi⟩,
  ⟨highNodesPart05, Row0106Part05.hi⟩,
  ⟨highNodesPart06, Row0106Part06.hi⟩,
  ⟨highNodesPart07, Row0106Part07.hi⟩,
  ⟨highNodesPart08, Row0106Part08.hi⟩,
  ⟨highNodesPart09, Row0106Part09.hi⟩,
  ⟨highNodesPart10, Row0106Part10.hi⟩,
  ⟨highNodesPart11, Row0106Part11.hi⟩,
  ⟨highNodesPart12, Row0106Part12.hi⟩,
  ⟨highNodesPart13, Row0106Part13.hi⟩,
  ⟨highNodesPart14, Row0106Part14.hi⟩,
  ⟨highNodesPart15, Row0106Part15.hi⟩,
  ⟨highNodesPart16, Row0106Part16.hi⟩,
  ⟨highNodesPart17, Row0106Part17.hi⟩,
  ⟨highNodesPart18, Row0106Part18.hi⟩,
  ⟨highNodesPart19, Row0106Part19.hi⟩,
  ⟨highNodesPart20, Row0106Part20.hi⟩,
  ⟨highNodesPart21, Row0106Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb1b382aad3569caddf59cdd0f15e0ceb9a77039da631d190174e8980418c4b4049c546b42004046ecbeef3967b8e114d11bdc6dd908bee72abe2a324fbe670ef70c1e57811236ff7b8af743c4810269214ba269466275abfd9d1770758f0d226671a95cccf251084345e342c7190f7c59939aa8907b7536ad1100a94ae727d96a4246e26639972b3d120c64344aa3f136b2de067d8c6b48c35bcb0246b306be3c69e6c1b5dac901b8bbc5cd0ca53b3ce8d8ceff509e4341f92fcf04a9b9b91be661383c9f198fe5b2f62d99c29ff47baec1bb5ed2bfcbb09e0463bdbfd89f680594e06c27023198b64d03ab9164455735c629d40e0146bd3e0e1e2a115f130694bec833247a525e7d7fcbd5d82520deca8788b2a33d9a2798df227e3afc2bb56ab73b784a3f8bb3aab45e2fa232b9fa332f783e386725a5360334de3ce5c597dbdc1db8ff1a2ff40df4a27353eb824c1266483287af9fb3aa0b87483619c292ffd3ae7c84c94ee4fe96a38de331e9d1f0439bd92812c1b456513fedc19c5dac9d5808ee8e2bfa8b7238629b54a0c7174a7385695a66e403c2756b003587fa0eb7e1c30b473f7aafad957df033ed0570a3c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0106Part00.hi_sum,
    Row0106Part01.hi_sum,
    Row0106Part02.hi_sum,
    Row0106Part03.hi_sum,
    Row0106Part04.hi_sum,
    Row0106Part05.hi_sum,
    Row0106Part06.hi_sum,
    Row0106Part07.hi_sum,
    Row0106Part08.hi_sum,
    Row0106Part09.hi_sum,
    Row0106Part10.hi_sum,
    Row0106Part11.hi_sum,
    Row0106Part12.hi_sum,
    Row0106Part13.hi_sum,
    Row0106Part14.hi_sum,
    Row0106Part15.hi_sum,
    Row0106Part16.hi_sum,
    Row0106Part17.hi_sum,
    Row0106Part18.hi_sum,
    Row0106Part19.hi_sum,
    Row0106Part20.hi_sum,
    Row0106Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (105 : Fin 1000) = true := by
  have hlo : (rowAt (105 : Fin 1000).val).lo = 0xb1b382aad3569caddf59cdd0f15e0ceb9a77039da631d190174e8980418c4b4049c546b42004046ecbeef3967b8e114d11bdc6dd908bee72abe2a324fbe670ef70c1e57811236ff7b8af743c4810269214ba269466275abfd9d1770758f0d226671a95cccf251084345e342c7190f7c59939aa8907b7536ad1100a94ae727d96a4246e26639972b3d120c64344aa3f136b2de067d8c6b48c35bcb0246b306be3c69e6c1b5dac901b8bbc5cd0ca53b3ce8d8ceff509e4341f92fcf04a9b9b91be661383c9f198fe5b2f62d99c29ff47baec1bb5ed2bfcbb09e0463bdbfd89f680594e06c27023198b64d03ab9164455735c629d40e0146bd3e0e1e2a115f130694bec833247a525e7d7fcbd5d82520deca8788b2a33d9a2798df227e3afc2bb56ab73b784a3f8bb3aab45e2fa232b9fa332f783e386725a5360334de3ce5c597dbdc1db8ff1a2ff40df4a27353eb824c1266483287af9fb3aa0b87483619c292ffd3ae7c84c94ee4fe96a38de331e9d1f0439bd92812c1b456513fedc19c5dac9d5808ee8e2bfa8b7238629b54a0c7174a7385695a66e403c2756b003587fa0eb7e1c30b473f7aafad957df033ed0570a37 := by decide +kernel
  have hden : bracketDen (focusAt (105 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb1b382aad3569caddf59cdd0f15e0ceb9a77039da631d190174e8980418c4b4049c546b42004046ecbeef3967b8e114d11bdc6dd908bee72abe2a324fbe670ef70c1e57811236ff7b8af743c4810269214ba269466275abfd9d1770758f0d226671a95cccf251084345e342c7190f7c59939aa8907b7536ad1100a94ae727d96a4246e26639972b3d120c64344aa3f136b2de067d8c6b48c35bcb0246b306be3c69e6c1b5dac901b8bbc5cd0ca53b3ce8d8ceff509e4341f92fcf04a9b9b91be661383c9f198fe5b2f62d99c29ff47baec1bb5ed2bfcbb09e0463bdbfd89f680594e06c27023198b64d03ab9164455735c629d40e0146bd3e0e1e2a115f130694bec833247a525e7d7fcbd5d82520deca8788b2a33d9a2798df227e3afc2bb56ab73b784a3f8bb3aab45e2fa232b9fa332f783e386725a5360334de3ce5c597dbdc1db8ff1a2ff40df4a27353eb824c1266483287af9fb3aa0b87483619c292ffd3ae7c84c94ee4fe96a38de331e9d1f0439bd92812c1b456513fedc19c5dac9d5808ee8e2bfa8b7238629b54a0c7174a7385695a66e403c2756b003587fa0eb7e1c30b473f7aafad957df033ed0570a37 : ℤ) + 5 = 0xb1b382aad3569caddf59cdd0f15e0ceb9a77039da631d190174e8980418c4b4049c546b42004046ecbeef3967b8e114d11bdc6dd908bee72abe2a324fbe670ef70c1e57811236ff7b8af743c4810269214ba269466275abfd9d1770758f0d226671a95cccf251084345e342c7190f7c59939aa8907b7536ad1100a94ae727d96a4246e26639972b3d120c64344aa3f136b2de067d8c6b48c35bcb0246b306be3c69e6c1b5dac901b8bbc5cd0ca53b3ce8d8ceff509e4341f92fcf04a9b9b91be661383c9f198fe5b2f62d99c29ff47baec1bb5ed2bfcbb09e0463bdbfd89f680594e06c27023198b64d03ab9164455735c629d40e0146bd3e0e1e2a115f130694bec833247a525e7d7fcbd5d82520deca8788b2a33d9a2798df227e3afc2bb56ab73b784a3f8bb3aab45e2fa232b9fa332f783e386725a5360334de3ce5c597dbdc1db8ff1a2ff40df4a27353eb824c1266483287af9fb3aa0b87483619c292ffd3ae7c84c94ee4fe96a38de331e9d1f0439bd92812c1b456513fedc19c5dac9d5808ee8e2bfa8b7238629b54a0c7174a7385695a66e403c2756b003587fa0eb7e1c30b473f7aafad957df033ed0570a3c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0106 :
    betaHardy (catalogLo (105 : Fin 1000)) * betaHardy (catalogHi (105 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
