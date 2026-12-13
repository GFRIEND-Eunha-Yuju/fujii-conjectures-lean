import Fujii.HardyHigh.Row0057Part00
import Fujii.HardyHigh.Row0057Part01
import Fujii.HardyHigh.Row0057Part02
import Fujii.HardyHigh.Row0057Part03
import Fujii.HardyHigh.Row0057Part04
import Fujii.HardyHigh.Row0057Part05
import Fujii.HardyHigh.Row0057Part06
import Fujii.HardyHigh.Row0057Part07
import Fujii.HardyHigh.Row0057Part08
import Fujii.HardyHigh.Row0057Part09
import Fujii.HardyHigh.Row0057Part10
import Fujii.HardyHigh.Row0057Part11
import Fujii.HardyHigh.Row0057Part12
import Fujii.HardyHigh.Row0057Part13
import Fujii.HardyHigh.Row0057Part14
import Fujii.HardyHigh.Row0057Part15
import Fujii.HardyHigh.Row0057Part16
import Fujii.HardyHigh.Row0057Part17
import Fujii.HardyHigh.Row0057Part18
import Fujii.HardyHigh.Row0057Part19
import Fujii.HardyHigh.Row0057Part20
import Fujii.HardyHigh.Row0057Part21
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
  ⟨highNodesPart00, Row0057Part00.lo⟩,
  ⟨highNodesPart01, Row0057Part01.lo⟩,
  ⟨highNodesPart02, Row0057Part02.lo⟩,
  ⟨highNodesPart03, Row0057Part03.lo⟩,
  ⟨highNodesPart04, Row0057Part04.lo⟩,
  ⟨highNodesPart05, Row0057Part05.lo⟩,
  ⟨highNodesPart06, Row0057Part06.lo⟩,
  ⟨highNodesPart07, Row0057Part07.lo⟩,
  ⟨highNodesPart08, Row0057Part08.lo⟩,
  ⟨highNodesPart09, Row0057Part09.lo⟩,
  ⟨highNodesPart10, Row0057Part10.lo⟩,
  ⟨highNodesPart11, Row0057Part11.lo⟩,
  ⟨highNodesPart12, Row0057Part12.lo⟩,
  ⟨highNodesPart13, Row0057Part13.lo⟩,
  ⟨highNodesPart14, Row0057Part14.lo⟩,
  ⟨highNodesPart15, Row0057Part15.lo⟩,
  ⟨highNodesPart16, Row0057Part16.lo⟩,
  ⟨highNodesPart17, Row0057Part17.lo⟩,
  ⟨highNodesPart18, Row0057Part18.lo⟩,
  ⟨highNodesPart19, Row0057Part19.lo⟩,
  ⟨highNodesPart20, Row0057Part20.lo⟩,
  ⟨highNodesPart21, Row0057Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6d428b9f6bd8b8a42b8546f5c8d950211815cedd4ed05c49c8dccbc9ad7bb488b83dd29c6349b6a7d23b2db20c302c74b63e597da0663745e84a619fc38e05ca64ef7367a472392b4c918e0bcdf90437f64f6eba9c7c3e551f0e874f269bbc8759517713474f4807031e6cc31fab002c25ed6fd5409ce65ed2dd8120824838ea6d6d515e997019cad019ca2cb1b84eb6a44430d90dd0fe9c4e69abfd189c7118d36e4f89ea0752fdbd1b74f99db9b7a82ba3cbfb79021239ebb7a3e1331e08a6940ca87d96a6bcba83f89449f67f29804e331ac6d372588115329fbf82fcb12140b3a3415fa0ae65466516be38cd6155183d9293153ac5d3a0f9a8f8eb06bf04aa94d351828dd2c9a6b704e3d0b3513c286084eea9a14d0ff17a3fe232f6c88ad9fd2e3603e7449760436d2602a3eb2875b3dd02d812c0740b06994596e7acd932688bffb99307b75a49b316b9c5007cbb9a58ec58c50c8352fcdd04bcc7af46e9c17e54eeeb718d1e8253cc9811d155745b8c833f051a1395588d6d802cdd0d5a1c6bf6a9347fe877179f08aa768f3db7d8e7f8b3a0f36c791e6f0b60425f39ed889275f1168f173c23a0ea2906efb0dc (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0057Part00.lo_sum,
    Row0057Part01.lo_sum,
    Row0057Part02.lo_sum,
    Row0057Part03.lo_sum,
    Row0057Part04.lo_sum,
    Row0057Part05.lo_sum,
    Row0057Part06.lo_sum,
    Row0057Part07.lo_sum,
    Row0057Part08.lo_sum,
    Row0057Part09.lo_sum,
    Row0057Part10.lo_sum,
    Row0057Part11.lo_sum,
    Row0057Part12.lo_sum,
    Row0057Part13.lo_sum,
    Row0057Part14.lo_sum,
    Row0057Part15.lo_sum,
    Row0057Part16.lo_sum,
    Row0057Part17.lo_sum,
    Row0057Part18.lo_sum,
    Row0057Part19.lo_sum,
    Row0057Part20.lo_sum,
    Row0057Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0057Part00.hi⟩,
  ⟨highNodesPart01, Row0057Part01.hi⟩,
  ⟨highNodesPart02, Row0057Part02.hi⟩,
  ⟨highNodesPart03, Row0057Part03.hi⟩,
  ⟨highNodesPart04, Row0057Part04.hi⟩,
  ⟨highNodesPart05, Row0057Part05.hi⟩,
  ⟨highNodesPart06, Row0057Part06.hi⟩,
  ⟨highNodesPart07, Row0057Part07.hi⟩,
  ⟨highNodesPart08, Row0057Part08.hi⟩,
  ⟨highNodesPart09, Row0057Part09.hi⟩,
  ⟨highNodesPart10, Row0057Part10.hi⟩,
  ⟨highNodesPart11, Row0057Part11.hi⟩,
  ⟨highNodesPart12, Row0057Part12.hi⟩,
  ⟨highNodesPart13, Row0057Part13.hi⟩,
  ⟨highNodesPart14, Row0057Part14.hi⟩,
  ⟨highNodesPart15, Row0057Part15.hi⟩,
  ⟨highNodesPart16, Row0057Part16.hi⟩,
  ⟨highNodesPart17, Row0057Part17.hi⟩,
  ⟨highNodesPart18, Row0057Part18.hi⟩,
  ⟨highNodesPart19, Row0057Part19.hi⟩,
  ⟨highNodesPart20, Row0057Part20.hi⟩,
  ⟨highNodesPart21, Row0057Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6d428b9f6bd8b8a42b8546f5c8d950211815cedd4ed05c49c8dccbc9ad7bb488b83dd29c6349b6a7d23b2db20c302c74b63e597da0663745e84a619fc38e05ca64ef7367a472392b4c918e0bcdf90437f64f6eba9c7c3e551f0e874f269bbc8759517713474f4807031e6cc31fab002c25ed6fd5409ce65ed2dd8120824838ea6d6d515e997019cad019ca2cb1b84eb6a44430d90dd0fe9c4e69abfd189c7118d36e4f89ea0752fdbd1b74f99db9b7a82ba3cbfb79021239ebb7a3e1331e08a6940ca87d96a6bcba83f89449f67f29804e331ac6d372588115329fbf82fcb12140b3a3415fa0ae65466516be38cd6155183d9293153ac5d3a0f9a8f8eb06bf04aa94d351828dd2c9a6b704e3d0b3513c286084eea9a14d0ff17a3fe232f6c88ad9fd2e3603e7449760436d2602a3eb2875b3dd02d812c0740b06994596e7acd932688bffb99307b75a49b316b9c5007cbb9a58ec58c50c8352fcdd04bcc7af46e9c17e54eeeb718d1e8253cc9811d155745b8c833f051a1395588d6d802cdd0d5a1c6bf6a9347fe877179f08aa768f3db7d8e7f8b3a0f36c791e6f0b60425f39ed889275f1168f173c23a0ea2906efb0e1 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0057Part00.hi_sum,
    Row0057Part01.hi_sum,
    Row0057Part02.hi_sum,
    Row0057Part03.hi_sum,
    Row0057Part04.hi_sum,
    Row0057Part05.hi_sum,
    Row0057Part06.hi_sum,
    Row0057Part07.hi_sum,
    Row0057Part08.hi_sum,
    Row0057Part09.hi_sum,
    Row0057Part10.hi_sum,
    Row0057Part11.hi_sum,
    Row0057Part12.hi_sum,
    Row0057Part13.hi_sum,
    Row0057Part14.hi_sum,
    Row0057Part15.hi_sum,
    Row0057Part16.hi_sum,
    Row0057Part17.hi_sum,
    Row0057Part18.hi_sum,
    Row0057Part19.hi_sum,
    Row0057Part20.hi_sum,
    Row0057Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (56 : Fin 1000) = true := by
  have hlo : (rowAt (56 : Fin 1000).val).lo = 0x6d428b9f6bd8b8a42b8546f5c8d950211815cedd4ed05c49c8dccbc9ad7bb488b83dd29c6349b6a7d23b2db20c302c74b63e597da0663745e84a619fc38e05ca64ef7367a472392b4c918e0bcdf90437f64f6eba9c7c3e551f0e874f269bbc8759517713474f4807031e6cc31fab002c25ed6fd5409ce65ed2dd8120824838ea6d6d515e997019cad019ca2cb1b84eb6a44430d90dd0fe9c4e69abfd189c7118d36e4f89ea0752fdbd1b74f99db9b7a82ba3cbfb79021239ebb7a3e1331e08a6940ca87d96a6bcba83f89449f67f29804e331ac6d372588115329fbf82fcb12140b3a3415fa0ae65466516be38cd6155183d9293153ac5d3a0f9a8f8eb06bf04aa94d351828dd2c9a6b704e3d0b3513c286084eea9a14d0ff17a3fe232f6c88ad9fd2e3603e7449760436d2602a3eb2875b3dd02d812c0740b06994596e7acd932688bffb99307b75a49b316b9c5007cbb9a58ec58c50c8352fcdd04bcc7af46e9c17e54eeeb718d1e8253cc9811d155745b8c833f051a1395588d6d802cdd0d5a1c6bf6a9347fe877179f08aa768f3db7d8e7f8b3a0f36c791e6f0b60425f39ed889275f1168f173c23a0ea2906efb0dc := by decide +kernel
  have hden : bracketDen (focusAt (56 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6d428b9f6bd8b8a42b8546f5c8d950211815cedd4ed05c49c8dccbc9ad7bb488b83dd29c6349b6a7d23b2db20c302c74b63e597da0663745e84a619fc38e05ca64ef7367a472392b4c918e0bcdf90437f64f6eba9c7c3e551f0e874f269bbc8759517713474f4807031e6cc31fab002c25ed6fd5409ce65ed2dd8120824838ea6d6d515e997019cad019ca2cb1b84eb6a44430d90dd0fe9c4e69abfd189c7118d36e4f89ea0752fdbd1b74f99db9b7a82ba3cbfb79021239ebb7a3e1331e08a6940ca87d96a6bcba83f89449f67f29804e331ac6d372588115329fbf82fcb12140b3a3415fa0ae65466516be38cd6155183d9293153ac5d3a0f9a8f8eb06bf04aa94d351828dd2c9a6b704e3d0b3513c286084eea9a14d0ff17a3fe232f6c88ad9fd2e3603e7449760436d2602a3eb2875b3dd02d812c0740b06994596e7acd932688bffb99307b75a49b316b9c5007cbb9a58ec58c50c8352fcdd04bcc7af46e9c17e54eeeb718d1e8253cc9811d155745b8c833f051a1395588d6d802cdd0d5a1c6bf6a9347fe877179f08aa768f3db7d8e7f8b3a0f36c791e6f0b60425f39ed889275f1168f173c23a0ea2906efb0dc : ℤ) + 5 = 0x6d428b9f6bd8b8a42b8546f5c8d950211815cedd4ed05c49c8dccbc9ad7bb488b83dd29c6349b6a7d23b2db20c302c74b63e597da0663745e84a619fc38e05ca64ef7367a472392b4c918e0bcdf90437f64f6eba9c7c3e551f0e874f269bbc8759517713474f4807031e6cc31fab002c25ed6fd5409ce65ed2dd8120824838ea6d6d515e997019cad019ca2cb1b84eb6a44430d90dd0fe9c4e69abfd189c7118d36e4f89ea0752fdbd1b74f99db9b7a82ba3cbfb79021239ebb7a3e1331e08a6940ca87d96a6bcba83f89449f67f29804e331ac6d372588115329fbf82fcb12140b3a3415fa0ae65466516be38cd6155183d9293153ac5d3a0f9a8f8eb06bf04aa94d351828dd2c9a6b704e3d0b3513c286084eea9a14d0ff17a3fe232f6c88ad9fd2e3603e7449760436d2602a3eb2875b3dd02d812c0740b06994596e7acd932688bffb99307b75a49b316b9c5007cbb9a58ec58c50c8352fcdd04bcc7af46e9c17e54eeeb718d1e8253cc9811d155745b8c833f051a1395588d6d802cdd0d5a1c6bf6a9347fe877179f08aa768f3db7d8e7f8b3a0f36c791e6f0b60425f39ed889275f1168f173c23a0ea2906efb0e1 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0057 :
    betaHardy (catalogLo (56 : Fin 1000)) * betaHardy (catalogHi (56 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
