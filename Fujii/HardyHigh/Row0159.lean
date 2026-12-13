import Fujii.HardyHigh.Row0159Part00
import Fujii.HardyHigh.Row0159Part01
import Fujii.HardyHigh.Row0159Part02
import Fujii.HardyHigh.Row0159Part03
import Fujii.HardyHigh.Row0159Part04
import Fujii.HardyHigh.Row0159Part05
import Fujii.HardyHigh.Row0159Part06
import Fujii.HardyHigh.Row0159Part07
import Fujii.HardyHigh.Row0159Part08
import Fujii.HardyHigh.Row0159Part09
import Fujii.HardyHigh.Row0159Part10
import Fujii.HardyHigh.Row0159Part11
import Fujii.HardyHigh.Row0159Part12
import Fujii.HardyHigh.Row0159Part13
import Fujii.HardyHigh.Row0159Part14
import Fujii.HardyHigh.Row0159Part15
import Fujii.HardyHigh.Row0159Part16
import Fujii.HardyHigh.Row0159Part17
import Fujii.HardyHigh.Row0159Part18
import Fujii.HardyHigh.Row0159Part19
import Fujii.HardyHigh.Row0159Part20
import Fujii.HardyHigh.Row0159Part21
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
  ⟨highNodesPart00, Row0159Part00.lo⟩,
  ⟨highNodesPart01, Row0159Part01.lo⟩,
  ⟨highNodesPart02, Row0159Part02.lo⟩,
  ⟨highNodesPart03, Row0159Part03.lo⟩,
  ⟨highNodesPart04, Row0159Part04.lo⟩,
  ⟨highNodesPart05, Row0159Part05.lo⟩,
  ⟨highNodesPart06, Row0159Part06.lo⟩,
  ⟨highNodesPart07, Row0159Part07.lo⟩,
  ⟨highNodesPart08, Row0159Part08.lo⟩,
  ⟨highNodesPart09, Row0159Part09.lo⟩,
  ⟨highNodesPart10, Row0159Part10.lo⟩,
  ⟨highNodesPart11, Row0159Part11.lo⟩,
  ⟨highNodesPart12, Row0159Part12.lo⟩,
  ⟨highNodesPart13, Row0159Part13.lo⟩,
  ⟨highNodesPart14, Row0159Part14.lo⟩,
  ⟨highNodesPart15, Row0159Part15.lo⟩,
  ⟨highNodesPart16, Row0159Part16.lo⟩,
  ⟨highNodesPart17, Row0159Part17.lo⟩,
  ⟨highNodesPart18, Row0159Part18.lo⟩,
  ⟨highNodesPart19, Row0159Part19.lo⟩,
  ⟨highNodesPart20, Row0159Part20.lo⟩,
  ⟨highNodesPart21, Row0159Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf5909c10edb573df8419a59839a4cbe4c554d8edc6984f2dcde813549e6943e6a265d222a0f71d006a4406707a38bc7cde35450346945231da91a18154a4f780860ba66cdbf18a1dccb3dcd2fd80f181f1044fd7985dd39e7a46a63303d020b8792c98fdd5e24655bec37f53148594e7eb804f58f65163855ae09ccacc94ae2aef5dbf8e7f3abb6a802be226d4ff5913719e42bf7c067691a2a219ac08aac0870ec2479e60c5afb44e15bef7a6f51fe5892fab61dd0ba40c3c2e8f6594059ac15be9ab5b9092b3b7045dbb65094de4744def2bbb10d49ab21fb861dcc248deae7dff7dfdd29c9092f8903cd6f9721f09e2eeff843e887a9c882799674dcb61852564ab4499758e0318649c8cdb83f79224cdf876c4b187b003fbf1ee5211d8928c9437e7222adc28e9fe14c83427107bb57e5ced48ac64b6c65f59546a2aa2ebc3e56631cdb17f425569133d422cff9932163e82bdf18aa9d2e2936622b2eac4af60626ee5a861a4f3871f5dbf218f76e2899b44999841d2761161e49a40d81744fbfd7ce1b31c6fb32e8290b409bdfed45ab585a3c42ff39bcff11b2d39cc8f8b0bb22980c378984775e39f65967850ba (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0159Part00.lo_sum,
    Row0159Part01.lo_sum,
    Row0159Part02.lo_sum,
    Row0159Part03.lo_sum,
    Row0159Part04.lo_sum,
    Row0159Part05.lo_sum,
    Row0159Part06.lo_sum,
    Row0159Part07.lo_sum,
    Row0159Part08.lo_sum,
    Row0159Part09.lo_sum,
    Row0159Part10.lo_sum,
    Row0159Part11.lo_sum,
    Row0159Part12.lo_sum,
    Row0159Part13.lo_sum,
    Row0159Part14.lo_sum,
    Row0159Part15.lo_sum,
    Row0159Part16.lo_sum,
    Row0159Part17.lo_sum,
    Row0159Part18.lo_sum,
    Row0159Part19.lo_sum,
    Row0159Part20.lo_sum,
    Row0159Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0159Part00.hi⟩,
  ⟨highNodesPart01, Row0159Part01.hi⟩,
  ⟨highNodesPart02, Row0159Part02.hi⟩,
  ⟨highNodesPart03, Row0159Part03.hi⟩,
  ⟨highNodesPart04, Row0159Part04.hi⟩,
  ⟨highNodesPart05, Row0159Part05.hi⟩,
  ⟨highNodesPart06, Row0159Part06.hi⟩,
  ⟨highNodesPart07, Row0159Part07.hi⟩,
  ⟨highNodesPart08, Row0159Part08.hi⟩,
  ⟨highNodesPart09, Row0159Part09.hi⟩,
  ⟨highNodesPart10, Row0159Part10.hi⟩,
  ⟨highNodesPart11, Row0159Part11.hi⟩,
  ⟨highNodesPart12, Row0159Part12.hi⟩,
  ⟨highNodesPart13, Row0159Part13.hi⟩,
  ⟨highNodesPart14, Row0159Part14.hi⟩,
  ⟨highNodesPart15, Row0159Part15.hi⟩,
  ⟨highNodesPart16, Row0159Part16.hi⟩,
  ⟨highNodesPart17, Row0159Part17.hi⟩,
  ⟨highNodesPart18, Row0159Part18.hi⟩,
  ⟨highNodesPart19, Row0159Part19.hi⟩,
  ⟨highNodesPart20, Row0159Part20.hi⟩,
  ⟨highNodesPart21, Row0159Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf5909c10edb573df8419a59839a4cbe4c554d8edc6984f2dcde813549e6943e6a265d222a0f71d006a4406707a38bc7cde35450346945231da91a18154a4f780860ba66cdbf18a1dccb3dcd2fd80f181f1044fd7985dd39e7a46a63303d020b8792c98fdd5e24655bec37f53148594e7eb804f58f65163855ae09ccacc94ae2aef5dbf8e7f3abb6a802be226d4ff5913719e42bf7c067691a2a219ac08aac0870ec2479e60c5afb44e15bef7a6f51fe5892fab61dd0ba40c3c2e8f6594059ac15be9ab5b9092b3b7045dbb65094de4744def2bbb10d49ab21fb861dcc248deae7dff7dfdd29c9092f8903cd6f9721f09e2eeff843e887a9c882799674dcb61852564ab4499758e0318649c8cdb83f79224cdf876c4b187b003fbf1ee5211d8928c9437e7222adc28e9fe14c83427107bb57e5ced48ac64b6c65f59546a2aa2ebc3e56631cdb17f425569133d422cff9932163e82bdf18aa9d2e2936622b2eac4af60626ee5a861a4f3871f5dbf218f76e2899b44999841d2761161e49a40d81744fbfd7ce1b31c6fb32e8290b409bdfed45ab585a3c42ff39bcff11b2d39cc8f8b0bb22980c378984775e39f65967850bf (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0159Part00.hi_sum,
    Row0159Part01.hi_sum,
    Row0159Part02.hi_sum,
    Row0159Part03.hi_sum,
    Row0159Part04.hi_sum,
    Row0159Part05.hi_sum,
    Row0159Part06.hi_sum,
    Row0159Part07.hi_sum,
    Row0159Part08.hi_sum,
    Row0159Part09.hi_sum,
    Row0159Part10.hi_sum,
    Row0159Part11.hi_sum,
    Row0159Part12.hi_sum,
    Row0159Part13.hi_sum,
    Row0159Part14.hi_sum,
    Row0159Part15.hi_sum,
    Row0159Part16.hi_sum,
    Row0159Part17.hi_sum,
    Row0159Part18.hi_sum,
    Row0159Part19.hi_sum,
    Row0159Part20.hi_sum,
    Row0159Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (158 : Fin 1000) = true := by
  have hlo : (rowAt (158 : Fin 1000).val).lo = 0xf5909c10edb573df8419a59839a4cbe4c554d8edc6984f2dcde813549e6943e6a265d222a0f71d006a4406707a38bc7cde35450346945231da91a18154a4f780860ba66cdbf18a1dccb3dcd2fd80f181f1044fd7985dd39e7a46a63303d020b8792c98fdd5e24655bec37f53148594e7eb804f58f65163855ae09ccacc94ae2aef5dbf8e7f3abb6a802be226d4ff5913719e42bf7c067691a2a219ac08aac0870ec2479e60c5afb44e15bef7a6f51fe5892fab61dd0ba40c3c2e8f6594059ac15be9ab5b9092b3b7045dbb65094de4744def2bbb10d49ab21fb861dcc248deae7dff7dfdd29c9092f8903cd6f9721f09e2eeff843e887a9c882799674dcb61852564ab4499758e0318649c8cdb83f79224cdf876c4b187b003fbf1ee5211d8928c9437e7222adc28e9fe14c83427107bb57e5ced48ac64b6c65f59546a2aa2ebc3e56631cdb17f425569133d422cff9932163e82bdf18aa9d2e2936622b2eac4af60626ee5a861a4f3871f5dbf218f76e2899b44999841d2761161e49a40d81744fbfd7ce1b31c6fb32e8290b409bdfed45ab585a3c42ff39bcff11b2d39cc8f8b0bb22980c378984775e39f65967850ba := by decide +kernel
  have hden : bracketDen (focusAt (158 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf5909c10edb573df8419a59839a4cbe4c554d8edc6984f2dcde813549e6943e6a265d222a0f71d006a4406707a38bc7cde35450346945231da91a18154a4f780860ba66cdbf18a1dccb3dcd2fd80f181f1044fd7985dd39e7a46a63303d020b8792c98fdd5e24655bec37f53148594e7eb804f58f65163855ae09ccacc94ae2aef5dbf8e7f3abb6a802be226d4ff5913719e42bf7c067691a2a219ac08aac0870ec2479e60c5afb44e15bef7a6f51fe5892fab61dd0ba40c3c2e8f6594059ac15be9ab5b9092b3b7045dbb65094de4744def2bbb10d49ab21fb861dcc248deae7dff7dfdd29c9092f8903cd6f9721f09e2eeff843e887a9c882799674dcb61852564ab4499758e0318649c8cdb83f79224cdf876c4b187b003fbf1ee5211d8928c9437e7222adc28e9fe14c83427107bb57e5ced48ac64b6c65f59546a2aa2ebc3e56631cdb17f425569133d422cff9932163e82bdf18aa9d2e2936622b2eac4af60626ee5a861a4f3871f5dbf218f76e2899b44999841d2761161e49a40d81744fbfd7ce1b31c6fb32e8290b409bdfed45ab585a3c42ff39bcff11b2d39cc8f8b0bb22980c378984775e39f65967850ba : ℤ) + 5 = 0xf5909c10edb573df8419a59839a4cbe4c554d8edc6984f2dcde813549e6943e6a265d222a0f71d006a4406707a38bc7cde35450346945231da91a18154a4f780860ba66cdbf18a1dccb3dcd2fd80f181f1044fd7985dd39e7a46a63303d020b8792c98fdd5e24655bec37f53148594e7eb804f58f65163855ae09ccacc94ae2aef5dbf8e7f3abb6a802be226d4ff5913719e42bf7c067691a2a219ac08aac0870ec2479e60c5afb44e15bef7a6f51fe5892fab61dd0ba40c3c2e8f6594059ac15be9ab5b9092b3b7045dbb65094de4744def2bbb10d49ab21fb861dcc248deae7dff7dfdd29c9092f8903cd6f9721f09e2eeff843e887a9c882799674dcb61852564ab4499758e0318649c8cdb83f79224cdf876c4b187b003fbf1ee5211d8928c9437e7222adc28e9fe14c83427107bb57e5ced48ac64b6c65f59546a2aa2ebc3e56631cdb17f425569133d422cff9932163e82bdf18aa9d2e2936622b2eac4af60626ee5a861a4f3871f5dbf218f76e2899b44999841d2761161e49a40d81744fbfd7ce1b31c6fb32e8290b409bdfed45ab585a3c42ff39bcff11b2d39cc8f8b0bb22980c378984775e39f65967850bf by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0159 :
    betaHardy (catalogLo (158 : Fin 1000)) * betaHardy (catalogHi (158 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
