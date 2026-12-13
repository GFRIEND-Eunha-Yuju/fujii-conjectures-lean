import Fujii.HardyHigh.Row0077Part00
import Fujii.HardyHigh.Row0077Part01
import Fujii.HardyHigh.Row0077Part02
import Fujii.HardyHigh.Row0077Part03
import Fujii.HardyHigh.Row0077Part04
import Fujii.HardyHigh.Row0077Part05
import Fujii.HardyHigh.Row0077Part06
import Fujii.HardyHigh.Row0077Part07
import Fujii.HardyHigh.Row0077Part08
import Fujii.HardyHigh.Row0077Part09
import Fujii.HardyHigh.Row0077Part10
import Fujii.HardyHigh.Row0077Part11
import Fujii.HardyHigh.Row0077Part12
import Fujii.HardyHigh.Row0077Part13
import Fujii.HardyHigh.Row0077Part14
import Fujii.HardyHigh.Row0077Part15
import Fujii.HardyHigh.Row0077Part16
import Fujii.HardyHigh.Row0077Part17
import Fujii.HardyHigh.Row0077Part18
import Fujii.HardyHigh.Row0077Part19
import Fujii.HardyHigh.Row0077Part20
import Fujii.HardyHigh.Row0077Part21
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
  ⟨highNodesPart00, Row0077Part00.lo⟩,
  ⟨highNodesPart01, Row0077Part01.lo⟩,
  ⟨highNodesPart02, Row0077Part02.lo⟩,
  ⟨highNodesPart03, Row0077Part03.lo⟩,
  ⟨highNodesPart04, Row0077Part04.lo⟩,
  ⟨highNodesPart05, Row0077Part05.lo⟩,
  ⟨highNodesPart06, Row0077Part06.lo⟩,
  ⟨highNodesPart07, Row0077Part07.lo⟩,
  ⟨highNodesPart08, Row0077Part08.lo⟩,
  ⟨highNodesPart09, Row0077Part09.lo⟩,
  ⟨highNodesPart10, Row0077Part10.lo⟩,
  ⟨highNodesPart11, Row0077Part11.lo⟩,
  ⟨highNodesPart12, Row0077Part12.lo⟩,
  ⟨highNodesPart13, Row0077Part13.lo⟩,
  ⟨highNodesPart14, Row0077Part14.lo⟩,
  ⟨highNodesPart15, Row0077Part15.lo⟩,
  ⟨highNodesPart16, Row0077Part16.lo⟩,
  ⟨highNodesPart17, Row0077Part17.lo⟩,
  ⟨highNodesPart18, Row0077Part18.lo⟩,
  ⟨highNodesPart19, Row0077Part19.lo⟩,
  ⟨highNodesPart20, Row0077Part20.lo⟩,
  ⟨highNodesPart21, Row0077Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x8a751140c3c928fb0c213478ee8906db169fff27e9c6feb568cd643dd1d57bb0aae380698caa26030270e34036188f4f47a959997994a661cbd5e0fd1a346ec6ccfe99b53ef026188bc5de059a3b8a60f646b301db6aca806e9fbeddba7df1179d803a2b5ecb517656a9253a2de060c33ef7006f38b4f1cf6ed5d5fe37229400615ab825ac8bd49aa738d5bc22e36c8a1f94aaeb00c7393c9a06d2c756484a22d1e2dca7f5b20b888d60721ac1f7556e708c5eb744a24967d08996214065298292261577f87788700b83e88d4a9959e07f1a4d943b4447827ea0490f61788c9fa280ed2be3edba8be212d7cf2ab4a58370870bfd3b2e934bb8e585985d973cc3ddcb3ac970fffa91f8cb40996ac04c5942421eb6622421ebf20818f27a11e41390fa208e885aed5220ff92278b348cb3eefb591a6c29d4c37e74f7bbe12119518a3b34f1971d561552f90eec8483111494b22b46968fe4954c7104618d33064ba8a58c4cde4ffcb9b190f2dc6b3890ce314a8340500cdfc1021d1c1e00405ccc6e80533550f7d7e1517c687b9667d309354ac828868d4f77b5b20e96d0ddf0dbe8df0687fab41eff2ade5321b13918b230 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0077Part00.lo_sum,
    Row0077Part01.lo_sum,
    Row0077Part02.lo_sum,
    Row0077Part03.lo_sum,
    Row0077Part04.lo_sum,
    Row0077Part05.lo_sum,
    Row0077Part06.lo_sum,
    Row0077Part07.lo_sum,
    Row0077Part08.lo_sum,
    Row0077Part09.lo_sum,
    Row0077Part10.lo_sum,
    Row0077Part11.lo_sum,
    Row0077Part12.lo_sum,
    Row0077Part13.lo_sum,
    Row0077Part14.lo_sum,
    Row0077Part15.lo_sum,
    Row0077Part16.lo_sum,
    Row0077Part17.lo_sum,
    Row0077Part18.lo_sum,
    Row0077Part19.lo_sum,
    Row0077Part20.lo_sum,
    Row0077Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0077Part00.hi⟩,
  ⟨highNodesPart01, Row0077Part01.hi⟩,
  ⟨highNodesPart02, Row0077Part02.hi⟩,
  ⟨highNodesPart03, Row0077Part03.hi⟩,
  ⟨highNodesPart04, Row0077Part04.hi⟩,
  ⟨highNodesPart05, Row0077Part05.hi⟩,
  ⟨highNodesPart06, Row0077Part06.hi⟩,
  ⟨highNodesPart07, Row0077Part07.hi⟩,
  ⟨highNodesPart08, Row0077Part08.hi⟩,
  ⟨highNodesPart09, Row0077Part09.hi⟩,
  ⟨highNodesPart10, Row0077Part10.hi⟩,
  ⟨highNodesPart11, Row0077Part11.hi⟩,
  ⟨highNodesPart12, Row0077Part12.hi⟩,
  ⟨highNodesPart13, Row0077Part13.hi⟩,
  ⟨highNodesPart14, Row0077Part14.hi⟩,
  ⟨highNodesPart15, Row0077Part15.hi⟩,
  ⟨highNodesPart16, Row0077Part16.hi⟩,
  ⟨highNodesPart17, Row0077Part17.hi⟩,
  ⟨highNodesPart18, Row0077Part18.hi⟩,
  ⟨highNodesPart19, Row0077Part19.hi⟩,
  ⟨highNodesPart20, Row0077Part20.hi⟩,
  ⟨highNodesPart21, Row0077Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x8a751140c3c928fb0c213478ee8906db169fff27e9c6feb568cd643dd1d57bb0aae380698caa26030270e34036188f4f47a959997994a661cbd5e0fd1a346ec6ccfe99b53ef026188bc5de059a3b8a60f646b301db6aca806e9fbeddba7df1179d803a2b5ecb517656a9253a2de060c33ef7006f38b4f1cf6ed5d5fe37229400615ab825ac8bd49aa738d5bc22e36c8a1f94aaeb00c7393c9a06d2c756484a22d1e2dca7f5b20b888d60721ac1f7556e708c5eb744a24967d08996214065298292261577f87788700b83e88d4a9959e07f1a4d943b4447827ea0490f61788c9fa280ed2be3edba8be212d7cf2ab4a58370870bfd3b2e934bb8e585985d973cc3ddcb3ac970fffa91f8cb40996ac04c5942421eb6622421ebf20818f27a11e41390fa208e885aed5220ff92278b348cb3eefb591a6c29d4c37e74f7bbe12119518a3b34f1971d561552f90eec8483111494b22b46968fe4954c7104618d33064ba8a58c4cde4ffcb9b190f2dc6b3890ce314a8340500cdfc1021d1c1e00405ccc6e80533550f7d7e1517c687b9667d309354ac828868d4f77b5b20e96d0ddf0dbe8df0687fab41eff2ade5321b13918b235 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0077Part00.hi_sum,
    Row0077Part01.hi_sum,
    Row0077Part02.hi_sum,
    Row0077Part03.hi_sum,
    Row0077Part04.hi_sum,
    Row0077Part05.hi_sum,
    Row0077Part06.hi_sum,
    Row0077Part07.hi_sum,
    Row0077Part08.hi_sum,
    Row0077Part09.hi_sum,
    Row0077Part10.hi_sum,
    Row0077Part11.hi_sum,
    Row0077Part12.hi_sum,
    Row0077Part13.hi_sum,
    Row0077Part14.hi_sum,
    Row0077Part15.hi_sum,
    Row0077Part16.hi_sum,
    Row0077Part17.hi_sum,
    Row0077Part18.hi_sum,
    Row0077Part19.hi_sum,
    Row0077Part20.hi_sum,
    Row0077Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (76 : Fin 1000) = true := by
  have hlo : (rowAt (76 : Fin 1000).val).lo = 0x8a751140c3c928fb0c213478ee8906db169fff27e9c6feb568cd643dd1d57bb0aae380698caa26030270e34036188f4f47a959997994a661cbd5e0fd1a346ec6ccfe99b53ef026188bc5de059a3b8a60f646b301db6aca806e9fbeddba7df1179d803a2b5ecb517656a9253a2de060c33ef7006f38b4f1cf6ed5d5fe37229400615ab825ac8bd49aa738d5bc22e36c8a1f94aaeb00c7393c9a06d2c756484a22d1e2dca7f5b20b888d60721ac1f7556e708c5eb744a24967d08996214065298292261577f87788700b83e88d4a9959e07f1a4d943b4447827ea0490f61788c9fa280ed2be3edba8be212d7cf2ab4a58370870bfd3b2e934bb8e585985d973cc3ddcb3ac970fffa91f8cb40996ac04c5942421eb6622421ebf20818f27a11e41390fa208e885aed5220ff92278b348cb3eefb591a6c29d4c37e74f7bbe12119518a3b34f1971d561552f90eec8483111494b22b46968fe4954c7104618d33064ba8a58c4cde4ffcb9b190f2dc6b3890ce314a8340500cdfc1021d1c1e00405ccc6e80533550f7d7e1517c687b9667d309354ac828868d4f77b5b20e96d0ddf0dbe8df0687fab41eff2ade5321b13918b230 := by decide +kernel
  have hden : bracketDen (focusAt (76 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x8a751140c3c928fb0c213478ee8906db169fff27e9c6feb568cd643dd1d57bb0aae380698caa26030270e34036188f4f47a959997994a661cbd5e0fd1a346ec6ccfe99b53ef026188bc5de059a3b8a60f646b301db6aca806e9fbeddba7df1179d803a2b5ecb517656a9253a2de060c33ef7006f38b4f1cf6ed5d5fe37229400615ab825ac8bd49aa738d5bc22e36c8a1f94aaeb00c7393c9a06d2c756484a22d1e2dca7f5b20b888d60721ac1f7556e708c5eb744a24967d08996214065298292261577f87788700b83e88d4a9959e07f1a4d943b4447827ea0490f61788c9fa280ed2be3edba8be212d7cf2ab4a58370870bfd3b2e934bb8e585985d973cc3ddcb3ac970fffa91f8cb40996ac04c5942421eb6622421ebf20818f27a11e41390fa208e885aed5220ff92278b348cb3eefb591a6c29d4c37e74f7bbe12119518a3b34f1971d561552f90eec8483111494b22b46968fe4954c7104618d33064ba8a58c4cde4ffcb9b190f2dc6b3890ce314a8340500cdfc1021d1c1e00405ccc6e80533550f7d7e1517c687b9667d309354ac828868d4f77b5b20e96d0ddf0dbe8df0687fab41eff2ade5321b13918b230 : ℤ) + 5 = 0x8a751140c3c928fb0c213478ee8906db169fff27e9c6feb568cd643dd1d57bb0aae380698caa26030270e34036188f4f47a959997994a661cbd5e0fd1a346ec6ccfe99b53ef026188bc5de059a3b8a60f646b301db6aca806e9fbeddba7df1179d803a2b5ecb517656a9253a2de060c33ef7006f38b4f1cf6ed5d5fe37229400615ab825ac8bd49aa738d5bc22e36c8a1f94aaeb00c7393c9a06d2c756484a22d1e2dca7f5b20b888d60721ac1f7556e708c5eb744a24967d08996214065298292261577f87788700b83e88d4a9959e07f1a4d943b4447827ea0490f61788c9fa280ed2be3edba8be212d7cf2ab4a58370870bfd3b2e934bb8e585985d973cc3ddcb3ac970fffa91f8cb40996ac04c5942421eb6622421ebf20818f27a11e41390fa208e885aed5220ff92278b348cb3eefb591a6c29d4c37e74f7bbe12119518a3b34f1971d561552f90eec8483111494b22b46968fe4954c7104618d33064ba8a58c4cde4ffcb9b190f2dc6b3890ce314a8340500cdfc1021d1c1e00405ccc6e80533550f7d7e1517c687b9667d309354ac828868d4f77b5b20e96d0ddf0dbe8df0687fab41eff2ade5321b13918b235 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0077 :
    betaHardy (catalogLo (76 : Fin 1000)) * betaHardy (catalogHi (76 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
