import Fujii.HardyHigh.Row0058Part00
import Fujii.HardyHigh.Row0058Part01
import Fujii.HardyHigh.Row0058Part02
import Fujii.HardyHigh.Row0058Part03
import Fujii.HardyHigh.Row0058Part04
import Fujii.HardyHigh.Row0058Part05
import Fujii.HardyHigh.Row0058Part06
import Fujii.HardyHigh.Row0058Part07
import Fujii.HardyHigh.Row0058Part08
import Fujii.HardyHigh.Row0058Part09
import Fujii.HardyHigh.Row0058Part10
import Fujii.HardyHigh.Row0058Part11
import Fujii.HardyHigh.Row0058Part12
import Fujii.HardyHigh.Row0058Part13
import Fujii.HardyHigh.Row0058Part14
import Fujii.HardyHigh.Row0058Part15
import Fujii.HardyHigh.Row0058Part16
import Fujii.HardyHigh.Row0058Part17
import Fujii.HardyHigh.Row0058Part18
import Fujii.HardyHigh.Row0058Part19
import Fujii.HardyHigh.Row0058Part20
import Fujii.HardyHigh.Row0058Part21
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
  ⟨highNodesPart00, Row0058Part00.lo⟩,
  ⟨highNodesPart01, Row0058Part01.lo⟩,
  ⟨highNodesPart02, Row0058Part02.lo⟩,
  ⟨highNodesPart03, Row0058Part03.lo⟩,
  ⟨highNodesPart04, Row0058Part04.lo⟩,
  ⟨highNodesPart05, Row0058Part05.lo⟩,
  ⟨highNodesPart06, Row0058Part06.lo⟩,
  ⟨highNodesPart07, Row0058Part07.lo⟩,
  ⟨highNodesPart08, Row0058Part08.lo⟩,
  ⟨highNodesPart09, Row0058Part09.lo⟩,
  ⟨highNodesPart10, Row0058Part10.lo⟩,
  ⟨highNodesPart11, Row0058Part11.lo⟩,
  ⟨highNodesPart12, Row0058Part12.lo⟩,
  ⟨highNodesPart13, Row0058Part13.lo⟩,
  ⟨highNodesPart14, Row0058Part14.lo⟩,
  ⟨highNodesPart15, Row0058Part15.lo⟩,
  ⟨highNodesPart16, Row0058Part16.lo⟩,
  ⟨highNodesPart17, Row0058Part17.lo⟩,
  ⟨highNodesPart18, Row0058Part18.lo⟩,
  ⟨highNodesPart19, Row0058Part19.lo⟩,
  ⟨highNodesPart20, Row0058Part20.lo⟩,
  ⟨highNodesPart21, Row0058Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6e7fe6524a93c0c46b9e06f0c91f5b73b98450353dd7fa1b2389dac3ded55d08e06cea7f83b43c6ce153312ea3c89664f481e2e6431ce7a389f775214b4d20c173eeceaf58527c8c62bfed8522283dbbbc636651e06e87af202e8ad395862df2f9912b290d6d2787d3c276a6de388ee6f6e4651523d8d358c357228884a9c23d68ef286a46f16f2f80c756629efab62c07eabe5a2ee65bce6092ea90de5171adb7d718fe56ccf63bc35cb1e9578c2a5a4a52cd9d695bd78b9478ea5d37cc6cf7fd504678a8c51a44eec9aa77dd59a473d579a43cc4a69e92476925ea0d1d5f422ba9bccaa835ad77d364b0dcb731f234fc35ce363a971935aed48d0c8eb65f4a39b2ec17967a1c6eefa37d697272674bec7c00c15c8f7ad94c57523646278a04e5221499adcd35eb58c96b3dfe3d6cbb7aaf3f42f5597a1e30fd1b06c727e5dde191679db5aaa5f9c195b998735ff44584cb0af0332710e70fd8c76d84629f93f10f5748da43568be9c71afa3adf4024fa0a4f68594e45a308488fb73da886b331f2950f5a5639921eb7e3d01a7987723329c0a97731e2f3e539c9fc43a5114b5dbdeae81ef7f209353eb434e26b5b08c8 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0058Part00.lo_sum,
    Row0058Part01.lo_sum,
    Row0058Part02.lo_sum,
    Row0058Part03.lo_sum,
    Row0058Part04.lo_sum,
    Row0058Part05.lo_sum,
    Row0058Part06.lo_sum,
    Row0058Part07.lo_sum,
    Row0058Part08.lo_sum,
    Row0058Part09.lo_sum,
    Row0058Part10.lo_sum,
    Row0058Part11.lo_sum,
    Row0058Part12.lo_sum,
    Row0058Part13.lo_sum,
    Row0058Part14.lo_sum,
    Row0058Part15.lo_sum,
    Row0058Part16.lo_sum,
    Row0058Part17.lo_sum,
    Row0058Part18.lo_sum,
    Row0058Part19.lo_sum,
    Row0058Part20.lo_sum,
    Row0058Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0058Part00.hi⟩,
  ⟨highNodesPart01, Row0058Part01.hi⟩,
  ⟨highNodesPart02, Row0058Part02.hi⟩,
  ⟨highNodesPart03, Row0058Part03.hi⟩,
  ⟨highNodesPart04, Row0058Part04.hi⟩,
  ⟨highNodesPart05, Row0058Part05.hi⟩,
  ⟨highNodesPart06, Row0058Part06.hi⟩,
  ⟨highNodesPart07, Row0058Part07.hi⟩,
  ⟨highNodesPart08, Row0058Part08.hi⟩,
  ⟨highNodesPart09, Row0058Part09.hi⟩,
  ⟨highNodesPart10, Row0058Part10.hi⟩,
  ⟨highNodesPart11, Row0058Part11.hi⟩,
  ⟨highNodesPart12, Row0058Part12.hi⟩,
  ⟨highNodesPart13, Row0058Part13.hi⟩,
  ⟨highNodesPart14, Row0058Part14.hi⟩,
  ⟨highNodesPart15, Row0058Part15.hi⟩,
  ⟨highNodesPart16, Row0058Part16.hi⟩,
  ⟨highNodesPart17, Row0058Part17.hi⟩,
  ⟨highNodesPart18, Row0058Part18.hi⟩,
  ⟨highNodesPart19, Row0058Part19.hi⟩,
  ⟨highNodesPart20, Row0058Part20.hi⟩,
  ⟨highNodesPart21, Row0058Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6e7fe6524a93c0c46b9e06f0c91f5b73b98450353dd7fa1b2389dac3ded55d08e06cea7f83b43c6ce153312ea3c89664f481e2e6431ce7a389f775214b4d20c173eeceaf58527c8c62bfed8522283dbbbc636651e06e87af202e8ad395862df2f9912b290d6d2787d3c276a6de388ee6f6e4651523d8d358c357228884a9c23d68ef286a46f16f2f80c756629efab62c07eabe5a2ee65bce6092ea90de5171adb7d718fe56ccf63bc35cb1e9578c2a5a4a52cd9d695bd78b9478ea5d37cc6cf7fd504678a8c51a44eec9aa77dd59a473d579a43cc4a69e92476925ea0d1d5f422ba9bccaa835ad77d364b0dcb731f234fc35ce363a971935aed48d0c8eb65f4a39b2ec17967a1c6eefa37d697272674bec7c00c15c8f7ad94c57523646278a04e5221499adcd35eb58c96b3dfe3d6cbb7aaf3f42f5597a1e30fd1b06c727e5dde191679db5aaa5f9c195b998735ff44584cb0af0332710e70fd8c76d84629f93f10f5748da43568be9c71afa3adf4024fa0a4f68594e45a308488fb73da886b331f2950f5a5639921eb7e3d01a7987723329c0a97731e2f3e539c9fc43a5114b5dbdeae81ef7f209353eb434e26b5b08cd (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0058Part00.hi_sum,
    Row0058Part01.hi_sum,
    Row0058Part02.hi_sum,
    Row0058Part03.hi_sum,
    Row0058Part04.hi_sum,
    Row0058Part05.hi_sum,
    Row0058Part06.hi_sum,
    Row0058Part07.hi_sum,
    Row0058Part08.hi_sum,
    Row0058Part09.hi_sum,
    Row0058Part10.hi_sum,
    Row0058Part11.hi_sum,
    Row0058Part12.hi_sum,
    Row0058Part13.hi_sum,
    Row0058Part14.hi_sum,
    Row0058Part15.hi_sum,
    Row0058Part16.hi_sum,
    Row0058Part17.hi_sum,
    Row0058Part18.hi_sum,
    Row0058Part19.hi_sum,
    Row0058Part20.hi_sum,
    Row0058Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (57 : Fin 1000) = true := by
  have hlo : (rowAt (57 : Fin 1000).val).lo = 0x6e7fe6524a93c0c46b9e06f0c91f5b73b98450353dd7fa1b2389dac3ded55d08e06cea7f83b43c6ce153312ea3c89664f481e2e6431ce7a389f775214b4d20c173eeceaf58527c8c62bfed8522283dbbbc636651e06e87af202e8ad395862df2f9912b290d6d2787d3c276a6de388ee6f6e4651523d8d358c357228884a9c23d68ef286a46f16f2f80c756629efab62c07eabe5a2ee65bce6092ea90de5171adb7d718fe56ccf63bc35cb1e9578c2a5a4a52cd9d695bd78b9478ea5d37cc6cf7fd504678a8c51a44eec9aa77dd59a473d579a43cc4a69e92476925ea0d1d5f422ba9bccaa835ad77d364b0dcb731f234fc35ce363a971935aed48d0c8eb65f4a39b2ec17967a1c6eefa37d697272674bec7c00c15c8f7ad94c57523646278a04e5221499adcd35eb58c96b3dfe3d6cbb7aaf3f42f5597a1e30fd1b06c727e5dde191679db5aaa5f9c195b998735ff44584cb0af0332710e70fd8c76d84629f93f10f5748da43568be9c71afa3adf4024fa0a4f68594e45a308488fb73da886b331f2950f5a5639921eb7e3d01a7987723329c0a97731e2f3e539c9fc43a5114b5dbdeae81ef7f209353eb434e26b5b08c8 := by decide +kernel
  have hden : bracketDen (focusAt (57 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6e7fe6524a93c0c46b9e06f0c91f5b73b98450353dd7fa1b2389dac3ded55d08e06cea7f83b43c6ce153312ea3c89664f481e2e6431ce7a389f775214b4d20c173eeceaf58527c8c62bfed8522283dbbbc636651e06e87af202e8ad395862df2f9912b290d6d2787d3c276a6de388ee6f6e4651523d8d358c357228884a9c23d68ef286a46f16f2f80c756629efab62c07eabe5a2ee65bce6092ea90de5171adb7d718fe56ccf63bc35cb1e9578c2a5a4a52cd9d695bd78b9478ea5d37cc6cf7fd504678a8c51a44eec9aa77dd59a473d579a43cc4a69e92476925ea0d1d5f422ba9bccaa835ad77d364b0dcb731f234fc35ce363a971935aed48d0c8eb65f4a39b2ec17967a1c6eefa37d697272674bec7c00c15c8f7ad94c57523646278a04e5221499adcd35eb58c96b3dfe3d6cbb7aaf3f42f5597a1e30fd1b06c727e5dde191679db5aaa5f9c195b998735ff44584cb0af0332710e70fd8c76d84629f93f10f5748da43568be9c71afa3adf4024fa0a4f68594e45a308488fb73da886b331f2950f5a5639921eb7e3d01a7987723329c0a97731e2f3e539c9fc43a5114b5dbdeae81ef7f209353eb434e26b5b08c8 : ℤ) + 5 = 0x6e7fe6524a93c0c46b9e06f0c91f5b73b98450353dd7fa1b2389dac3ded55d08e06cea7f83b43c6ce153312ea3c89664f481e2e6431ce7a389f775214b4d20c173eeceaf58527c8c62bfed8522283dbbbc636651e06e87af202e8ad395862df2f9912b290d6d2787d3c276a6de388ee6f6e4651523d8d358c357228884a9c23d68ef286a46f16f2f80c756629efab62c07eabe5a2ee65bce6092ea90de5171adb7d718fe56ccf63bc35cb1e9578c2a5a4a52cd9d695bd78b9478ea5d37cc6cf7fd504678a8c51a44eec9aa77dd59a473d579a43cc4a69e92476925ea0d1d5f422ba9bccaa835ad77d364b0dcb731f234fc35ce363a971935aed48d0c8eb65f4a39b2ec17967a1c6eefa37d697272674bec7c00c15c8f7ad94c57523646278a04e5221499adcd35eb58c96b3dfe3d6cbb7aaf3f42f5597a1e30fd1b06c727e5dde191679db5aaa5f9c195b998735ff44584cb0af0332710e70fd8c76d84629f93f10f5748da43568be9c71afa3adf4024fa0a4f68594e45a308488fb73da886b331f2950f5a5639921eb7e3d01a7987723329c0a97731e2f3e539c9fc43a5114b5dbdeae81ef7f209353eb434e26b5b08cd by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0058 :
    betaHardy (catalogLo (57 : Fin 1000)) * betaHardy (catalogHi (57 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
