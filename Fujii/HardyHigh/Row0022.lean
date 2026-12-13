import Fujii.HardyHigh.Row0022Part00
import Fujii.HardyHigh.Row0022Part01
import Fujii.HardyHigh.Row0022Part02
import Fujii.HardyHigh.Row0022Part03
import Fujii.HardyHigh.Row0022Part04
import Fujii.HardyHigh.Row0022Part05
import Fujii.HardyHigh.Row0022Part06
import Fujii.HardyHigh.Row0022Part07
import Fujii.HardyHigh.Row0022Part08
import Fujii.HardyHigh.Row0022Part09
import Fujii.HardyHigh.Row0022Part10
import Fujii.HardyHigh.Row0022Part11
import Fujii.HardyHigh.Row0022Part12
import Fujii.HardyHigh.Row0022Part13
import Fujii.HardyHigh.Row0022Part14
import Fujii.HardyHigh.Row0022Part15
import Fujii.HardyHigh.Row0022Part16
import Fujii.HardyHigh.Row0022Part17
import Fujii.HardyHigh.Row0022Part18
import Fujii.HardyHigh.Row0022Part19
import Fujii.HardyHigh.Row0022Part20
import Fujii.HardyHigh.Row0022Part21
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
  ⟨highNodesPart00, Row0022Part00.lo⟩,
  ⟨highNodesPart01, Row0022Part01.lo⟩,
  ⟨highNodesPart02, Row0022Part02.lo⟩,
  ⟨highNodesPart03, Row0022Part03.lo⟩,
  ⟨highNodesPart04, Row0022Part04.lo⟩,
  ⟨highNodesPart05, Row0022Part05.lo⟩,
  ⟨highNodesPart06, Row0022Part06.lo⟩,
  ⟨highNodesPart07, Row0022Part07.lo⟩,
  ⟨highNodesPart08, Row0022Part08.lo⟩,
  ⟨highNodesPart09, Row0022Part09.lo⟩,
  ⟨highNodesPart10, Row0022Part10.lo⟩,
  ⟨highNodesPart11, Row0022Part11.lo⟩,
  ⟨highNodesPart12, Row0022Part12.lo⟩,
  ⟨highNodesPart13, Row0022Part13.lo⟩,
  ⟨highNodesPart14, Row0022Part14.lo⟩,
  ⟨highNodesPart15, Row0022Part15.lo⟩,
  ⟨highNodesPart16, Row0022Part16.lo⟩,
  ⟨highNodesPart17, Row0022Part17.lo⟩,
  ⟨highNodesPart18, Row0022Part18.lo⟩,
  ⟨highNodesPart19, Row0022Part19.lo⟩,
  ⟨highNodesPart20, Row0022Part20.lo⟩,
  ⟨highNodesPart21, Row0022Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x34c4d1701634f8d5895d9b552ca7b1806c6113d1fcc5dab8f7a5c4e7fb67fc15763dc1ed0a29f2832aeeff77ddf8ed7c86b2b48c4f76e0ba1387b225c28af52c834fc82c92250a30c7932574f22847fc9eaec5a3976c79cd5feaf4b48ffdb35e8dccc246cf06464a6b83552ebda1e9f3e3ba2832995a503e4956f0c1f7d8e657a9c6daf3c170e3270bf6dfb2ccff955c1cbda9b5716c601b873e01a9705c9d36873cc6b6f5b69a63685444e68a360385a6ad79f200742e95b70ade0cb7cbb30f3b023bc255e316a60f99deb0f43408e98b015af473a55cedaec71c47272023c3514da321bc6490a9587803c8d70e5124c1acfb703af558df195ac5eb0f0b79e8463866760a1858342ebe2e3476151a9b5a20bbf3f49efb33fe86d1420169f0fdaee02cbc0e8a1e6e706ad749724171f786d36711058eda904a5c9e31242edb9807c690e86ebe6cc78a23bd96c053fa1976e6fd6b8643e3ba1bbb6caa00b954bc2f6f2946cf98c2d7b973c7360fdc1adfec264e91872f70d66b0b928a6de075327bf797708fd14368ece2d0568b719b73cc246ab8a7083069f5ea200aeb1300b0c5b2e35a6fb0677cb92dc47e348b469ff8 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0022Part00.lo_sum,
    Row0022Part01.lo_sum,
    Row0022Part02.lo_sum,
    Row0022Part03.lo_sum,
    Row0022Part04.lo_sum,
    Row0022Part05.lo_sum,
    Row0022Part06.lo_sum,
    Row0022Part07.lo_sum,
    Row0022Part08.lo_sum,
    Row0022Part09.lo_sum,
    Row0022Part10.lo_sum,
    Row0022Part11.lo_sum,
    Row0022Part12.lo_sum,
    Row0022Part13.lo_sum,
    Row0022Part14.lo_sum,
    Row0022Part15.lo_sum,
    Row0022Part16.lo_sum,
    Row0022Part17.lo_sum,
    Row0022Part18.lo_sum,
    Row0022Part19.lo_sum,
    Row0022Part20.lo_sum,
    Row0022Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0022Part00.hi⟩,
  ⟨highNodesPart01, Row0022Part01.hi⟩,
  ⟨highNodesPart02, Row0022Part02.hi⟩,
  ⟨highNodesPart03, Row0022Part03.hi⟩,
  ⟨highNodesPart04, Row0022Part04.hi⟩,
  ⟨highNodesPart05, Row0022Part05.hi⟩,
  ⟨highNodesPart06, Row0022Part06.hi⟩,
  ⟨highNodesPart07, Row0022Part07.hi⟩,
  ⟨highNodesPart08, Row0022Part08.hi⟩,
  ⟨highNodesPart09, Row0022Part09.hi⟩,
  ⟨highNodesPart10, Row0022Part10.hi⟩,
  ⟨highNodesPart11, Row0022Part11.hi⟩,
  ⟨highNodesPart12, Row0022Part12.hi⟩,
  ⟨highNodesPart13, Row0022Part13.hi⟩,
  ⟨highNodesPart14, Row0022Part14.hi⟩,
  ⟨highNodesPart15, Row0022Part15.hi⟩,
  ⟨highNodesPart16, Row0022Part16.hi⟩,
  ⟨highNodesPart17, Row0022Part17.hi⟩,
  ⟨highNodesPart18, Row0022Part18.hi⟩,
  ⟨highNodesPart19, Row0022Part19.hi⟩,
  ⟨highNodesPart20, Row0022Part20.hi⟩,
  ⟨highNodesPart21, Row0022Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x34c4d1701634f8d5895d9b552ca7b1806c6113d1fcc5dab8f7a5c4e7fb67fc15763dc1ed0a29f2832aeeff77ddf8ed7c86b2b48c4f76e0ba1387b225c28af52c834fc82c92250a30c7932574f22847fc9eaec5a3976c79cd5feaf4b48ffdb35e8dccc246cf06464a6b83552ebda1e9f3e3ba2832995a503e4956f0c1f7d8e657a9c6daf3c170e3270bf6dfb2ccff955c1cbda9b5716c601b873e01a9705c9d36873cc6b6f5b69a63685444e68a360385a6ad79f200742e95b70ade0cb7cbb30f3b023bc255e316a60f99deb0f43408e98b015af473a55cedaec71c47272023c3514da321bc6490a9587803c8d70e5124c1acfb703af558df195ac5eb0f0b79e8463866760a1858342ebe2e3476151a9b5a20bbf3f49efb33fe86d1420169f0fdaee02cbc0e8a1e6e706ad749724171f786d36711058eda904a5c9e31242edb9807c690e86ebe6cc78a23bd96c053fa1976e6fd6b8643e3ba1bbb6caa00b954bc2f6f2946cf98c2d7b973c7360fdc1adfec264e91872f70d66b0b928a6de075327bf797708fd14368ece2d0568b719b73cc246ab8a7083069f5ea200aeb1300b0c5b2e35a6fb0677cb92dc47e348b469ffd (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0022Part00.hi_sum,
    Row0022Part01.hi_sum,
    Row0022Part02.hi_sum,
    Row0022Part03.hi_sum,
    Row0022Part04.hi_sum,
    Row0022Part05.hi_sum,
    Row0022Part06.hi_sum,
    Row0022Part07.hi_sum,
    Row0022Part08.hi_sum,
    Row0022Part09.hi_sum,
    Row0022Part10.hi_sum,
    Row0022Part11.hi_sum,
    Row0022Part12.hi_sum,
    Row0022Part13.hi_sum,
    Row0022Part14.hi_sum,
    Row0022Part15.hi_sum,
    Row0022Part16.hi_sum,
    Row0022Part17.hi_sum,
    Row0022Part18.hi_sum,
    Row0022Part19.hi_sum,
    Row0022Part20.hi_sum,
    Row0022Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (21 : Fin 1000) = true := by
  have hlo : (rowAt (21 : Fin 1000).val).lo = 0x34c4d1701634f8d5895d9b552ca7b1806c6113d1fcc5dab8f7a5c4e7fb67fc15763dc1ed0a29f2832aeeff77ddf8ed7c86b2b48c4f76e0ba1387b225c28af52c834fc82c92250a30c7932574f22847fc9eaec5a3976c79cd5feaf4b48ffdb35e8dccc246cf06464a6b83552ebda1e9f3e3ba2832995a503e4956f0c1f7d8e657a9c6daf3c170e3270bf6dfb2ccff955c1cbda9b5716c601b873e01a9705c9d36873cc6b6f5b69a63685444e68a360385a6ad79f200742e95b70ade0cb7cbb30f3b023bc255e316a60f99deb0f43408e98b015af473a55cedaec71c47272023c3514da321bc6490a9587803c8d70e5124c1acfb703af558df195ac5eb0f0b79e8463866760a1858342ebe2e3476151a9b5a20bbf3f49efb33fe86d1420169f0fdaee02cbc0e8a1e6e706ad749724171f786d36711058eda904a5c9e31242edb9807c690e86ebe6cc78a23bd96c053fa1976e6fd6b8643e3ba1bbb6caa00b954bc2f6f2946cf98c2d7b973c7360fdc1adfec264e91872f70d66b0b928a6de075327bf797708fd14368ece2d0568b719b73cc246ab8a7083069f5ea200aeb1300b0c5b2e35a6fb0677cb92dc47e348b469ff8 := by decide +kernel
  have hden : bracketDen (focusAt (21 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x34c4d1701634f8d5895d9b552ca7b1806c6113d1fcc5dab8f7a5c4e7fb67fc15763dc1ed0a29f2832aeeff77ddf8ed7c86b2b48c4f76e0ba1387b225c28af52c834fc82c92250a30c7932574f22847fc9eaec5a3976c79cd5feaf4b48ffdb35e8dccc246cf06464a6b83552ebda1e9f3e3ba2832995a503e4956f0c1f7d8e657a9c6daf3c170e3270bf6dfb2ccff955c1cbda9b5716c601b873e01a9705c9d36873cc6b6f5b69a63685444e68a360385a6ad79f200742e95b70ade0cb7cbb30f3b023bc255e316a60f99deb0f43408e98b015af473a55cedaec71c47272023c3514da321bc6490a9587803c8d70e5124c1acfb703af558df195ac5eb0f0b79e8463866760a1858342ebe2e3476151a9b5a20bbf3f49efb33fe86d1420169f0fdaee02cbc0e8a1e6e706ad749724171f786d36711058eda904a5c9e31242edb9807c690e86ebe6cc78a23bd96c053fa1976e6fd6b8643e3ba1bbb6caa00b954bc2f6f2946cf98c2d7b973c7360fdc1adfec264e91872f70d66b0b928a6de075327bf797708fd14368ece2d0568b719b73cc246ab8a7083069f5ea200aeb1300b0c5b2e35a6fb0677cb92dc47e348b469ff8 : ℤ) + 5 = 0x34c4d1701634f8d5895d9b552ca7b1806c6113d1fcc5dab8f7a5c4e7fb67fc15763dc1ed0a29f2832aeeff77ddf8ed7c86b2b48c4f76e0ba1387b225c28af52c834fc82c92250a30c7932574f22847fc9eaec5a3976c79cd5feaf4b48ffdb35e8dccc246cf06464a6b83552ebda1e9f3e3ba2832995a503e4956f0c1f7d8e657a9c6daf3c170e3270bf6dfb2ccff955c1cbda9b5716c601b873e01a9705c9d36873cc6b6f5b69a63685444e68a360385a6ad79f200742e95b70ade0cb7cbb30f3b023bc255e316a60f99deb0f43408e98b015af473a55cedaec71c47272023c3514da321bc6490a9587803c8d70e5124c1acfb703af558df195ac5eb0f0b79e8463866760a1858342ebe2e3476151a9b5a20bbf3f49efb33fe86d1420169f0fdaee02cbc0e8a1e6e706ad749724171f786d36711058eda904a5c9e31242edb9807c690e86ebe6cc78a23bd96c053fa1976e6fd6b8643e3ba1bbb6caa00b954bc2f6f2946cf98c2d7b973c7360fdc1adfec264e91872f70d66b0b928a6de075327bf797708fd14368ece2d0568b719b73cc246ab8a7083069f5ea200aeb1300b0c5b2e35a6fb0677cb92dc47e348b469ffd by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0022 :
    betaHardy (catalogLo (21 : Fin 1000)) * betaHardy (catalogHi (21 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
