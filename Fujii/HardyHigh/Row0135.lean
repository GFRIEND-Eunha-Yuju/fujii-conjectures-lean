import Fujii.HardyHigh.Row0135Part00
import Fujii.HardyHigh.Row0135Part01
import Fujii.HardyHigh.Row0135Part02
import Fujii.HardyHigh.Row0135Part03
import Fujii.HardyHigh.Row0135Part04
import Fujii.HardyHigh.Row0135Part05
import Fujii.HardyHigh.Row0135Part06
import Fujii.HardyHigh.Row0135Part07
import Fujii.HardyHigh.Row0135Part08
import Fujii.HardyHigh.Row0135Part09
import Fujii.HardyHigh.Row0135Part10
import Fujii.HardyHigh.Row0135Part11
import Fujii.HardyHigh.Row0135Part12
import Fujii.HardyHigh.Row0135Part13
import Fujii.HardyHigh.Row0135Part14
import Fujii.HardyHigh.Row0135Part15
import Fujii.HardyHigh.Row0135Part16
import Fujii.HardyHigh.Row0135Part17
import Fujii.HardyHigh.Row0135Part18
import Fujii.HardyHigh.Row0135Part19
import Fujii.HardyHigh.Row0135Part20
import Fujii.HardyHigh.Row0135Part21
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
  ⟨highNodesPart00, Row0135Part00.lo⟩,
  ⟨highNodesPart01, Row0135Part01.lo⟩,
  ⟨highNodesPart02, Row0135Part02.lo⟩,
  ⟨highNodesPart03, Row0135Part03.lo⟩,
  ⟨highNodesPart04, Row0135Part04.lo⟩,
  ⟨highNodesPart05, Row0135Part05.lo⟩,
  ⟨highNodesPart06, Row0135Part06.lo⟩,
  ⟨highNodesPart07, Row0135Part07.lo⟩,
  ⟨highNodesPart08, Row0135Part08.lo⟩,
  ⟨highNodesPart09, Row0135Part09.lo⟩,
  ⟨highNodesPart10, Row0135Part10.lo⟩,
  ⟨highNodesPart11, Row0135Part11.lo⟩,
  ⟨highNodesPart12, Row0135Part12.lo⟩,
  ⟨highNodesPart13, Row0135Part13.lo⟩,
  ⟨highNodesPart14, Row0135Part14.lo⟩,
  ⟨highNodesPart15, Row0135Part15.lo⟩,
  ⟨highNodesPart16, Row0135Part16.lo⟩,
  ⟨highNodesPart17, Row0135Part17.lo⟩,
  ⟨highNodesPart18, Row0135Part18.lo⟩,
  ⟨highNodesPart19, Row0135Part19.lo⟩,
  ⟨highNodesPart20, Row0135Part20.lo⟩,
  ⟨highNodesPart21, Row0135Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd7cb37ae75b87b86d90e74bf215cc62124d0e9b2dcee14f617e5f47d9b375ad78858fa9c3051d9d630c9d906fee79ef5ae2b238bdbf91b05f31cdcb3dd11ccb1c7c2be901c7d58e05f075d870a42b92459e63ff7b7cfafd319b1efd877c9447076c0bfcb20a00bc78d77c046ab0c13df78bdd5ec413e545b7a505a8cfaba0e8cd436fbf407a3667d6bdadcdc8235ed8f0feacbe203235997898e230c3af33ce23aefa14005e893218cd7c59a67421ae50ff6421aca42691c580eac0b7a96d9f00f63d15022975cbcec85c0b8232a223666091b6dee7a2963eafb18c524d3c8b7a57bd74e2978515c919074e7b956fd2e89a9e97f5cad95e88e06fd1d48ee286791cfe259a2803230ddbc15d66db84251a7da1a95addaf9c46e58cb6dd5ba91f0c7de61f990925d7da793bfaa7e54234532f0e595295a399ba3cea1657e582269d5045b7854a6d2ceec7c89ac59e4832a94ffedfa42567612148665271d5b886e3d67e5fb91b1e5b008749b5a0aa514a8d4511034cbf92183069746cd35eda84056d937936a174931de6804e7806b3cde1b3689295c90533b0a6ebfe030116cb63d3b79a55b318d95b9bb4ab265b4e8be3a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0135Part00.lo_sum,
    Row0135Part01.lo_sum,
    Row0135Part02.lo_sum,
    Row0135Part03.lo_sum,
    Row0135Part04.lo_sum,
    Row0135Part05.lo_sum,
    Row0135Part06.lo_sum,
    Row0135Part07.lo_sum,
    Row0135Part08.lo_sum,
    Row0135Part09.lo_sum,
    Row0135Part10.lo_sum,
    Row0135Part11.lo_sum,
    Row0135Part12.lo_sum,
    Row0135Part13.lo_sum,
    Row0135Part14.lo_sum,
    Row0135Part15.lo_sum,
    Row0135Part16.lo_sum,
    Row0135Part17.lo_sum,
    Row0135Part18.lo_sum,
    Row0135Part19.lo_sum,
    Row0135Part20.lo_sum,
    Row0135Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0135Part00.hi⟩,
  ⟨highNodesPart01, Row0135Part01.hi⟩,
  ⟨highNodesPart02, Row0135Part02.hi⟩,
  ⟨highNodesPart03, Row0135Part03.hi⟩,
  ⟨highNodesPart04, Row0135Part04.hi⟩,
  ⟨highNodesPart05, Row0135Part05.hi⟩,
  ⟨highNodesPart06, Row0135Part06.hi⟩,
  ⟨highNodesPart07, Row0135Part07.hi⟩,
  ⟨highNodesPart08, Row0135Part08.hi⟩,
  ⟨highNodesPart09, Row0135Part09.hi⟩,
  ⟨highNodesPart10, Row0135Part10.hi⟩,
  ⟨highNodesPart11, Row0135Part11.hi⟩,
  ⟨highNodesPart12, Row0135Part12.hi⟩,
  ⟨highNodesPart13, Row0135Part13.hi⟩,
  ⟨highNodesPart14, Row0135Part14.hi⟩,
  ⟨highNodesPart15, Row0135Part15.hi⟩,
  ⟨highNodesPart16, Row0135Part16.hi⟩,
  ⟨highNodesPart17, Row0135Part17.hi⟩,
  ⟨highNodesPart18, Row0135Part18.hi⟩,
  ⟨highNodesPart19, Row0135Part19.hi⟩,
  ⟨highNodesPart20, Row0135Part20.hi⟩,
  ⟨highNodesPart21, Row0135Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd7cb37ae75b87b86d90e74bf215cc62124d0e9b2dcee14f617e5f47d9b375ad78858fa9c3051d9d630c9d906fee79ef5ae2b238bdbf91b05f31cdcb3dd11ccb1c7c2be901c7d58e05f075d870a42b92459e63ff7b7cfafd319b1efd877c9447076c0bfcb20a00bc78d77c046ab0c13df78bdd5ec413e545b7a505a8cfaba0e8cd436fbf407a3667d6bdadcdc8235ed8f0feacbe203235997898e230c3af33ce23aefa14005e893218cd7c59a67421ae50ff6421aca42691c580eac0b7a96d9f00f63d15022975cbcec85c0b8232a223666091b6dee7a2963eafb18c524d3c8b7a57bd74e2978515c919074e7b956fd2e89a9e97f5cad95e88e06fd1d48ee286791cfe259a2803230ddbc15d66db84251a7da1a95addaf9c46e58cb6dd5ba91f0c7de61f990925d7da793bfaa7e54234532f0e595295a399ba3cea1657e582269d5045b7854a6d2ceec7c89ac59e4832a94ffedfa42567612148665271d5b886e3d67e5fb91b1e5b008749b5a0aa514a8d4511034cbf92183069746cd35eda84056d937936a174931de6804e7806b3cde1b3689295c90533b0a6ebfe030116cb63d3b79a55b318d95b9bb4ab265b4e8be3f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0135Part00.hi_sum,
    Row0135Part01.hi_sum,
    Row0135Part02.hi_sum,
    Row0135Part03.hi_sum,
    Row0135Part04.hi_sum,
    Row0135Part05.hi_sum,
    Row0135Part06.hi_sum,
    Row0135Part07.hi_sum,
    Row0135Part08.hi_sum,
    Row0135Part09.hi_sum,
    Row0135Part10.hi_sum,
    Row0135Part11.hi_sum,
    Row0135Part12.hi_sum,
    Row0135Part13.hi_sum,
    Row0135Part14.hi_sum,
    Row0135Part15.hi_sum,
    Row0135Part16.hi_sum,
    Row0135Part17.hi_sum,
    Row0135Part18.hi_sum,
    Row0135Part19.hi_sum,
    Row0135Part20.hi_sum,
    Row0135Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (134 : Fin 1000) = true := by
  have hlo : (rowAt (134 : Fin 1000).val).lo = 0xd7cb37ae75b87b86d90e74bf215cc62124d0e9b2dcee14f617e5f47d9b375ad78858fa9c3051d9d630c9d906fee79ef5ae2b238bdbf91b05f31cdcb3dd11ccb1c7c2be901c7d58e05f075d870a42b92459e63ff7b7cfafd319b1efd877c9447076c0bfcb20a00bc78d77c046ab0c13df78bdd5ec413e545b7a505a8cfaba0e8cd436fbf407a3667d6bdadcdc8235ed8f0feacbe203235997898e230c3af33ce23aefa14005e893218cd7c59a67421ae50ff6421aca42691c580eac0b7a96d9f00f63d15022975cbcec85c0b8232a223666091b6dee7a2963eafb18c524d3c8b7a57bd74e2978515c919074e7b956fd2e89a9e97f5cad95e88e06fd1d48ee286791cfe259a2803230ddbc15d66db84251a7da1a95addaf9c46e58cb6dd5ba91f0c7de61f990925d7da793bfaa7e54234532f0e595295a399ba3cea1657e582269d5045b7854a6d2ceec7c89ac59e4832a94ffedfa42567612148665271d5b886e3d67e5fb91b1e5b008749b5a0aa514a8d4511034cbf92183069746cd35eda84056d937936a174931de6804e7806b3cde1b3689295c90533b0a6ebfe030116cb63d3b79a55b318d95b9bb4ab265b4e8be3a := by decide +kernel
  have hden : bracketDen (focusAt (134 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd7cb37ae75b87b86d90e74bf215cc62124d0e9b2dcee14f617e5f47d9b375ad78858fa9c3051d9d630c9d906fee79ef5ae2b238bdbf91b05f31cdcb3dd11ccb1c7c2be901c7d58e05f075d870a42b92459e63ff7b7cfafd319b1efd877c9447076c0bfcb20a00bc78d77c046ab0c13df78bdd5ec413e545b7a505a8cfaba0e8cd436fbf407a3667d6bdadcdc8235ed8f0feacbe203235997898e230c3af33ce23aefa14005e893218cd7c59a67421ae50ff6421aca42691c580eac0b7a96d9f00f63d15022975cbcec85c0b8232a223666091b6dee7a2963eafb18c524d3c8b7a57bd74e2978515c919074e7b956fd2e89a9e97f5cad95e88e06fd1d48ee286791cfe259a2803230ddbc15d66db84251a7da1a95addaf9c46e58cb6dd5ba91f0c7de61f990925d7da793bfaa7e54234532f0e595295a399ba3cea1657e582269d5045b7854a6d2ceec7c89ac59e4832a94ffedfa42567612148665271d5b886e3d67e5fb91b1e5b008749b5a0aa514a8d4511034cbf92183069746cd35eda84056d937936a174931de6804e7806b3cde1b3689295c90533b0a6ebfe030116cb63d3b79a55b318d95b9bb4ab265b4e8be3a : ℤ) + 5 = 0xd7cb37ae75b87b86d90e74bf215cc62124d0e9b2dcee14f617e5f47d9b375ad78858fa9c3051d9d630c9d906fee79ef5ae2b238bdbf91b05f31cdcb3dd11ccb1c7c2be901c7d58e05f075d870a42b92459e63ff7b7cfafd319b1efd877c9447076c0bfcb20a00bc78d77c046ab0c13df78bdd5ec413e545b7a505a8cfaba0e8cd436fbf407a3667d6bdadcdc8235ed8f0feacbe203235997898e230c3af33ce23aefa14005e893218cd7c59a67421ae50ff6421aca42691c580eac0b7a96d9f00f63d15022975cbcec85c0b8232a223666091b6dee7a2963eafb18c524d3c8b7a57bd74e2978515c919074e7b956fd2e89a9e97f5cad95e88e06fd1d48ee286791cfe259a2803230ddbc15d66db84251a7da1a95addaf9c46e58cb6dd5ba91f0c7de61f990925d7da793bfaa7e54234532f0e595295a399ba3cea1657e582269d5045b7854a6d2ceec7c89ac59e4832a94ffedfa42567612148665271d5b886e3d67e5fb91b1e5b008749b5a0aa514a8d4511034cbf92183069746cd35eda84056d937936a174931de6804e7806b3cde1b3689295c90533b0a6ebfe030116cb63d3b79a55b318d95b9bb4ab265b4e8be3f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0135 :
    betaHardy (catalogLo (134 : Fin 1000)) * betaHardy (catalogHi (134 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
