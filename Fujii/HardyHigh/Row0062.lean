import Fujii.HardyHigh.Row0062Part00
import Fujii.HardyHigh.Row0062Part01
import Fujii.HardyHigh.Row0062Part02
import Fujii.HardyHigh.Row0062Part03
import Fujii.HardyHigh.Row0062Part04
import Fujii.HardyHigh.Row0062Part05
import Fujii.HardyHigh.Row0062Part06
import Fujii.HardyHigh.Row0062Part07
import Fujii.HardyHigh.Row0062Part08
import Fujii.HardyHigh.Row0062Part09
import Fujii.HardyHigh.Row0062Part10
import Fujii.HardyHigh.Row0062Part11
import Fujii.HardyHigh.Row0062Part12
import Fujii.HardyHigh.Row0062Part13
import Fujii.HardyHigh.Row0062Part14
import Fujii.HardyHigh.Row0062Part15
import Fujii.HardyHigh.Row0062Part16
import Fujii.HardyHigh.Row0062Part17
import Fujii.HardyHigh.Row0062Part18
import Fujii.HardyHigh.Row0062Part19
import Fujii.HardyHigh.Row0062Part20
import Fujii.HardyHigh.Row0062Part21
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
  ⟨highNodesPart00, Row0062Part00.lo⟩,
  ⟨highNodesPart01, Row0062Part01.lo⟩,
  ⟨highNodesPart02, Row0062Part02.lo⟩,
  ⟨highNodesPart03, Row0062Part03.lo⟩,
  ⟨highNodesPart04, Row0062Part04.lo⟩,
  ⟨highNodesPart05, Row0062Part05.lo⟩,
  ⟨highNodesPart06, Row0062Part06.lo⟩,
  ⟨highNodesPart07, Row0062Part07.lo⟩,
  ⟨highNodesPart08, Row0062Part08.lo⟩,
  ⟨highNodesPart09, Row0062Part09.lo⟩,
  ⟨highNodesPart10, Row0062Part10.lo⟩,
  ⟨highNodesPart11, Row0062Part11.lo⟩,
  ⟨highNodesPart12, Row0062Part12.lo⟩,
  ⟨highNodesPart13, Row0062Part13.lo⟩,
  ⟨highNodesPart14, Row0062Part14.lo⟩,
  ⟨highNodesPart15, Row0062Part15.lo⟩,
  ⟨highNodesPart16, Row0062Part16.lo⟩,
  ⟨highNodesPart17, Row0062Part17.lo⟩,
  ⟨highNodesPart18, Row0062Part18.lo⟩,
  ⟨highNodesPart19, Row0062Part19.lo⟩,
  ⟨highNodesPart20, Row0062Part20.lo⟩,
  ⟨highNodesPart21, Row0062Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x743175dc498699dc9ef1d8db4b98a8b14bc21d19a6137876d077df945967167c04f93945cfa265c2f39512231d43b05f4100b301a31bb831474a509368916773e1453621b6a7c97b4e543b83248bc34cb56480691272d6213f7f4e4bc578c28aefb722b9539bc55f8bfa7a61064bbe685db8dad268fe5a3370ec81f038a2bec0a3382bc97b98a8e362f6023cecf6cba8c69cb5cf1e3b843b5c4fa0d6bf29cfabd58874ed0a9b88fc7bb1da01ebb465f2f24791f5787f0a9759d5d4bba842c9cbfbdad9850fc07b1c312913a548cceb2c09560ad8c40d9bd089f3eab73b0b97e8cdd8b7686f5bf99267e50501b064b4144c956b506218266b56a04a45a8596d48bc4f2595d421453060c0f017f0ceb6468d94cac9870daa15e010d97470480316d857e967b3766c48ca16c2432eca5b2975465fc0fd886db37a710d08b42b5e8c599a23e1975ee15e677e6ed7c10084da6c408171f1311a5cdf1f75b15e0dd71caa115971702d504c976a04c9e6f1b6f5db16aaef2a943abcf9cd2608fe41e0fc79adc4bdc7ba942d37f99359a857c48337e714593ae319d8187865d64821f398b10e3810f7054d03a72523a424240642c1 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0062Part00.lo_sum,
    Row0062Part01.lo_sum,
    Row0062Part02.lo_sum,
    Row0062Part03.lo_sum,
    Row0062Part04.lo_sum,
    Row0062Part05.lo_sum,
    Row0062Part06.lo_sum,
    Row0062Part07.lo_sum,
    Row0062Part08.lo_sum,
    Row0062Part09.lo_sum,
    Row0062Part10.lo_sum,
    Row0062Part11.lo_sum,
    Row0062Part12.lo_sum,
    Row0062Part13.lo_sum,
    Row0062Part14.lo_sum,
    Row0062Part15.lo_sum,
    Row0062Part16.lo_sum,
    Row0062Part17.lo_sum,
    Row0062Part18.lo_sum,
    Row0062Part19.lo_sum,
    Row0062Part20.lo_sum,
    Row0062Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0062Part00.hi⟩,
  ⟨highNodesPart01, Row0062Part01.hi⟩,
  ⟨highNodesPart02, Row0062Part02.hi⟩,
  ⟨highNodesPart03, Row0062Part03.hi⟩,
  ⟨highNodesPart04, Row0062Part04.hi⟩,
  ⟨highNodesPart05, Row0062Part05.hi⟩,
  ⟨highNodesPart06, Row0062Part06.hi⟩,
  ⟨highNodesPart07, Row0062Part07.hi⟩,
  ⟨highNodesPart08, Row0062Part08.hi⟩,
  ⟨highNodesPart09, Row0062Part09.hi⟩,
  ⟨highNodesPart10, Row0062Part10.hi⟩,
  ⟨highNodesPart11, Row0062Part11.hi⟩,
  ⟨highNodesPart12, Row0062Part12.hi⟩,
  ⟨highNodesPart13, Row0062Part13.hi⟩,
  ⟨highNodesPart14, Row0062Part14.hi⟩,
  ⟨highNodesPart15, Row0062Part15.hi⟩,
  ⟨highNodesPart16, Row0062Part16.hi⟩,
  ⟨highNodesPart17, Row0062Part17.hi⟩,
  ⟨highNodesPart18, Row0062Part18.hi⟩,
  ⟨highNodesPart19, Row0062Part19.hi⟩,
  ⟨highNodesPart20, Row0062Part20.hi⟩,
  ⟨highNodesPart21, Row0062Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x743175dc498699dc9ef1d8db4b98a8b14bc21d19a6137876d077df945967167c04f93945cfa265c2f39512231d43b05f4100b301a31bb831474a509368916773e1453621b6a7c97b4e543b83248bc34cb56480691272d6213f7f4e4bc578c28aefb722b9539bc55f8bfa7a61064bbe685db8dad268fe5a3370ec81f038a2bec0a3382bc97b98a8e362f6023cecf6cba8c69cb5cf1e3b843b5c4fa0d6bf29cfabd58874ed0a9b88fc7bb1da01ebb465f2f24791f5787f0a9759d5d4bba842c9cbfbdad9850fc07b1c312913a548cceb2c09560ad8c40d9bd089f3eab73b0b97e8cdd8b7686f5bf99267e50501b064b4144c956b506218266b56a04a45a8596d48bc4f2595d421453060c0f017f0ceb6468d94cac9870daa15e010d97470480316d857e967b3766c48ca16c2432eca5b2975465fc0fd886db37a710d08b42b5e8c599a23e1975ee15e677e6ed7c10084da6c408171f1311a5cdf1f75b15e0dd71caa115971702d504c976a04c9e6f1b6f5db16aaef2a943abcf9cd2608fe41e0fc79adc4bdc7ba942d37f99359a857c48337e714593ae319d8187865d64821f398b10e3810f7054d03a72523a424240642c6 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0062Part00.hi_sum,
    Row0062Part01.hi_sum,
    Row0062Part02.hi_sum,
    Row0062Part03.hi_sum,
    Row0062Part04.hi_sum,
    Row0062Part05.hi_sum,
    Row0062Part06.hi_sum,
    Row0062Part07.hi_sum,
    Row0062Part08.hi_sum,
    Row0062Part09.hi_sum,
    Row0062Part10.hi_sum,
    Row0062Part11.hi_sum,
    Row0062Part12.hi_sum,
    Row0062Part13.hi_sum,
    Row0062Part14.hi_sum,
    Row0062Part15.hi_sum,
    Row0062Part16.hi_sum,
    Row0062Part17.hi_sum,
    Row0062Part18.hi_sum,
    Row0062Part19.hi_sum,
    Row0062Part20.hi_sum,
    Row0062Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (61 : Fin 1000) = true := by
  have hlo : (rowAt (61 : Fin 1000).val).lo = 0x743175dc498699dc9ef1d8db4b98a8b14bc21d19a6137876d077df945967167c04f93945cfa265c2f39512231d43b05f4100b301a31bb831474a509368916773e1453621b6a7c97b4e543b83248bc34cb56480691272d6213f7f4e4bc578c28aefb722b9539bc55f8bfa7a61064bbe685db8dad268fe5a3370ec81f038a2bec0a3382bc97b98a8e362f6023cecf6cba8c69cb5cf1e3b843b5c4fa0d6bf29cfabd58874ed0a9b88fc7bb1da01ebb465f2f24791f5787f0a9759d5d4bba842c9cbfbdad9850fc07b1c312913a548cceb2c09560ad8c40d9bd089f3eab73b0b97e8cdd8b7686f5bf99267e50501b064b4144c956b506218266b56a04a45a8596d48bc4f2595d421453060c0f017f0ceb6468d94cac9870daa15e010d97470480316d857e967b3766c48ca16c2432eca5b2975465fc0fd886db37a710d08b42b5e8c599a23e1975ee15e677e6ed7c10084da6c408171f1311a5cdf1f75b15e0dd71caa115971702d504c976a04c9e6f1b6f5db16aaef2a943abcf9cd2608fe41e0fc79adc4bdc7ba942d37f99359a857c48337e714593ae319d8187865d64821f398b10e3810f7054d03a72523a424240642c1 := by decide +kernel
  have hden : bracketDen (focusAt (61 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x743175dc498699dc9ef1d8db4b98a8b14bc21d19a6137876d077df945967167c04f93945cfa265c2f39512231d43b05f4100b301a31bb831474a509368916773e1453621b6a7c97b4e543b83248bc34cb56480691272d6213f7f4e4bc578c28aefb722b9539bc55f8bfa7a61064bbe685db8dad268fe5a3370ec81f038a2bec0a3382bc97b98a8e362f6023cecf6cba8c69cb5cf1e3b843b5c4fa0d6bf29cfabd58874ed0a9b88fc7bb1da01ebb465f2f24791f5787f0a9759d5d4bba842c9cbfbdad9850fc07b1c312913a548cceb2c09560ad8c40d9bd089f3eab73b0b97e8cdd8b7686f5bf99267e50501b064b4144c956b506218266b56a04a45a8596d48bc4f2595d421453060c0f017f0ceb6468d94cac9870daa15e010d97470480316d857e967b3766c48ca16c2432eca5b2975465fc0fd886db37a710d08b42b5e8c599a23e1975ee15e677e6ed7c10084da6c408171f1311a5cdf1f75b15e0dd71caa115971702d504c976a04c9e6f1b6f5db16aaef2a943abcf9cd2608fe41e0fc79adc4bdc7ba942d37f99359a857c48337e714593ae319d8187865d64821f398b10e3810f7054d03a72523a424240642c1 : ℤ) + 5 = 0x743175dc498699dc9ef1d8db4b98a8b14bc21d19a6137876d077df945967167c04f93945cfa265c2f39512231d43b05f4100b301a31bb831474a509368916773e1453621b6a7c97b4e543b83248bc34cb56480691272d6213f7f4e4bc578c28aefb722b9539bc55f8bfa7a61064bbe685db8dad268fe5a3370ec81f038a2bec0a3382bc97b98a8e362f6023cecf6cba8c69cb5cf1e3b843b5c4fa0d6bf29cfabd58874ed0a9b88fc7bb1da01ebb465f2f24791f5787f0a9759d5d4bba842c9cbfbdad9850fc07b1c312913a548cceb2c09560ad8c40d9bd089f3eab73b0b97e8cdd8b7686f5bf99267e50501b064b4144c956b506218266b56a04a45a8596d48bc4f2595d421453060c0f017f0ceb6468d94cac9870daa15e010d97470480316d857e967b3766c48ca16c2432eca5b2975465fc0fd886db37a710d08b42b5e8c599a23e1975ee15e677e6ed7c10084da6c408171f1311a5cdf1f75b15e0dd71caa115971702d504c976a04c9e6f1b6f5db16aaef2a943abcf9cd2608fe41e0fc79adc4bdc7ba942d37f99359a857c48337e714593ae319d8187865d64821f398b10e3810f7054d03a72523a424240642c6 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0062 :
    betaHardy (catalogLo (61 : Fin 1000)) * betaHardy (catalogHi (61 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
