import Fujii.HardyHigh.Row0107Part00
import Fujii.HardyHigh.Row0107Part01
import Fujii.HardyHigh.Row0107Part02
import Fujii.HardyHigh.Row0107Part03
import Fujii.HardyHigh.Row0107Part04
import Fujii.HardyHigh.Row0107Part05
import Fujii.HardyHigh.Row0107Part06
import Fujii.HardyHigh.Row0107Part07
import Fujii.HardyHigh.Row0107Part08
import Fujii.HardyHigh.Row0107Part09
import Fujii.HardyHigh.Row0107Part10
import Fujii.HardyHigh.Row0107Part11
import Fujii.HardyHigh.Row0107Part12
import Fujii.HardyHigh.Row0107Part13
import Fujii.HardyHigh.Row0107Part14
import Fujii.HardyHigh.Row0107Part15
import Fujii.HardyHigh.Row0107Part16
import Fujii.HardyHigh.Row0107Part17
import Fujii.HardyHigh.Row0107Part18
import Fujii.HardyHigh.Row0107Part19
import Fujii.HardyHigh.Row0107Part20
import Fujii.HardyHigh.Row0107Part21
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
  ⟨highNodesPart00, Row0107Part00.lo⟩,
  ⟨highNodesPart01, Row0107Part01.lo⟩,
  ⟨highNodesPart02, Row0107Part02.lo⟩,
  ⟨highNodesPart03, Row0107Part03.lo⟩,
  ⟨highNodesPart04, Row0107Part04.lo⟩,
  ⟨highNodesPart05, Row0107Part05.lo⟩,
  ⟨highNodesPart06, Row0107Part06.lo⟩,
  ⟨highNodesPart07, Row0107Part07.lo⟩,
  ⟨highNodesPart08, Row0107Part08.lo⟩,
  ⟨highNodesPart09, Row0107Part09.lo⟩,
  ⟨highNodesPart10, Row0107Part10.lo⟩,
  ⟨highNodesPart11, Row0107Part11.lo⟩,
  ⟨highNodesPart12, Row0107Part12.lo⟩,
  ⟨highNodesPart13, Row0107Part13.lo⟩,
  ⟨highNodesPart14, Row0107Part14.lo⟩,
  ⟨highNodesPart15, Row0107Part15.lo⟩,
  ⟨highNodesPart16, Row0107Part16.lo⟩,
  ⟨highNodesPart17, Row0107Part17.lo⟩,
  ⟨highNodesPart18, Row0107Part18.lo⟩,
  ⟨highNodesPart19, Row0107Part19.lo⟩,
  ⟨highNodesPart20, Row0107Part20.lo⟩,
  ⟨highNodesPart21, Row0107Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xb25cc49a1efbff801535b30d9e87c0750ed028746a147626cff23bbfeaab4a47a056b45e6d795bf633edbf39e8d92315859f1f1c679f205e9a51ec605745cd34807653bef3cc2b37359cbdcfa43450fa1139dacfad9d35cd0150f77adb916c59ff9e3fde273bf5d9b4c4ab0ed34075fab5f293e19db4e3f48b7b13e32b7ece20b876f9be662eda589a8f098de1cd9e1c85ebb593c9271c58a997ba1cb5082d45a3c925bbe3bdcbd5f54942b5242e6a372b77fc7659b31bd0657943a4090e59137536063e6501fd9717168e08baf58427fd1162a1ea35c0568669a2550f4c76b0d83ac8db5ce919f39b96ec4654733bca0895e405f9f8b52e7400558749f405eebd923ffea26dce7745616d77889503ba440097a11ec174937b7a67580c367300eb192e643b6f8c919534d355ae9ab5f3fcf37b0b2142b46f3c1ca42834b1714ad3d7deed5cadb2d623728b7d7ac5737844c5f9109273483419a3eaeb845b350ba6e2c2abd3b739cfdac8305e2cdccd2ec2740b92883969ad21ce2121906c4d67d22e5b5b64e9b57a9ff18b994f6f29282bd152b5a9e23cae3b80f16539897971d91bc47ced1ed5ee7a16b6742229970e8d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0107Part00.lo_sum,
    Row0107Part01.lo_sum,
    Row0107Part02.lo_sum,
    Row0107Part03.lo_sum,
    Row0107Part04.lo_sum,
    Row0107Part05.lo_sum,
    Row0107Part06.lo_sum,
    Row0107Part07.lo_sum,
    Row0107Part08.lo_sum,
    Row0107Part09.lo_sum,
    Row0107Part10.lo_sum,
    Row0107Part11.lo_sum,
    Row0107Part12.lo_sum,
    Row0107Part13.lo_sum,
    Row0107Part14.lo_sum,
    Row0107Part15.lo_sum,
    Row0107Part16.lo_sum,
    Row0107Part17.lo_sum,
    Row0107Part18.lo_sum,
    Row0107Part19.lo_sum,
    Row0107Part20.lo_sum,
    Row0107Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0107Part00.hi⟩,
  ⟨highNodesPart01, Row0107Part01.hi⟩,
  ⟨highNodesPart02, Row0107Part02.hi⟩,
  ⟨highNodesPart03, Row0107Part03.hi⟩,
  ⟨highNodesPart04, Row0107Part04.hi⟩,
  ⟨highNodesPart05, Row0107Part05.hi⟩,
  ⟨highNodesPart06, Row0107Part06.hi⟩,
  ⟨highNodesPart07, Row0107Part07.hi⟩,
  ⟨highNodesPart08, Row0107Part08.hi⟩,
  ⟨highNodesPart09, Row0107Part09.hi⟩,
  ⟨highNodesPart10, Row0107Part10.hi⟩,
  ⟨highNodesPart11, Row0107Part11.hi⟩,
  ⟨highNodesPart12, Row0107Part12.hi⟩,
  ⟨highNodesPart13, Row0107Part13.hi⟩,
  ⟨highNodesPart14, Row0107Part14.hi⟩,
  ⟨highNodesPart15, Row0107Part15.hi⟩,
  ⟨highNodesPart16, Row0107Part16.hi⟩,
  ⟨highNodesPart17, Row0107Part17.hi⟩,
  ⟨highNodesPart18, Row0107Part18.hi⟩,
  ⟨highNodesPart19, Row0107Part19.hi⟩,
  ⟨highNodesPart20, Row0107Part20.hi⟩,
  ⟨highNodesPart21, Row0107Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xb25cc49a1efbff801535b30d9e87c0750ed028746a147626cff23bbfeaab4a47a056b45e6d795bf633edbf39e8d92315859f1f1c679f205e9a51ec605745cd34807653bef3cc2b37359cbdcfa43450fa1139dacfad9d35cd0150f77adb916c59ff9e3fde273bf5d9b4c4ab0ed34075fab5f293e19db4e3f48b7b13e32b7ece20b876f9be662eda589a8f098de1cd9e1c85ebb593c9271c58a997ba1cb5082d45a3c925bbe3bdcbd5f54942b5242e6a372b77fc7659b31bd0657943a4090e59137536063e6501fd9717168e08baf58427fd1162a1ea35c0568669a2550f4c76b0d83ac8db5ce919f39b96ec4654733bca0895e405f9f8b52e7400558749f405eebd923ffea26dce7745616d77889503ba440097a11ec174937b7a67580c367300eb192e643b6f8c919534d355ae9ab5f3fcf37b0b2142b46f3c1ca42834b1714ad3d7deed5cadb2d623728b7d7ac5737844c5f9109273483419a3eaeb845b350ba6e2c2abd3b739cfdac8305e2cdccd2ec2740b92883969ad21ce2121906c4d67d22e5b5b64e9b57a9ff18b994f6f29282bd152b5a9e23cae3b80f16539897971d91bc47ced1ed5ee7a16b6742229970e92 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0107Part00.hi_sum,
    Row0107Part01.hi_sum,
    Row0107Part02.hi_sum,
    Row0107Part03.hi_sum,
    Row0107Part04.hi_sum,
    Row0107Part05.hi_sum,
    Row0107Part06.hi_sum,
    Row0107Part07.hi_sum,
    Row0107Part08.hi_sum,
    Row0107Part09.hi_sum,
    Row0107Part10.hi_sum,
    Row0107Part11.hi_sum,
    Row0107Part12.hi_sum,
    Row0107Part13.hi_sum,
    Row0107Part14.hi_sum,
    Row0107Part15.hi_sum,
    Row0107Part16.hi_sum,
    Row0107Part17.hi_sum,
    Row0107Part18.hi_sum,
    Row0107Part19.hi_sum,
    Row0107Part20.hi_sum,
    Row0107Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (106 : Fin 1000) = true := by
  have hlo : (rowAt (106 : Fin 1000).val).lo = 0xb25cc49a1efbff801535b30d9e87c0750ed028746a147626cff23bbfeaab4a47a056b45e6d795bf633edbf39e8d92315859f1f1c679f205e9a51ec605745cd34807653bef3cc2b37359cbdcfa43450fa1139dacfad9d35cd0150f77adb916c59ff9e3fde273bf5d9b4c4ab0ed34075fab5f293e19db4e3f48b7b13e32b7ece20b876f9be662eda589a8f098de1cd9e1c85ebb593c9271c58a997ba1cb5082d45a3c925bbe3bdcbd5f54942b5242e6a372b77fc7659b31bd0657943a4090e59137536063e6501fd9717168e08baf58427fd1162a1ea35c0568669a2550f4c76b0d83ac8db5ce919f39b96ec4654733bca0895e405f9f8b52e7400558749f405eebd923ffea26dce7745616d77889503ba440097a11ec174937b7a67580c367300eb192e643b6f8c919534d355ae9ab5f3fcf37b0b2142b46f3c1ca42834b1714ad3d7deed5cadb2d623728b7d7ac5737844c5f9109273483419a3eaeb845b350ba6e2c2abd3b739cfdac8305e2cdccd2ec2740b92883969ad21ce2121906c4d67d22e5b5b64e9b57a9ff18b994f6f29282bd152b5a9e23cae3b80f16539897971d91bc47ced1ed5ee7a16b6742229970e8d := by decide +kernel
  have hden : bracketDen (focusAt (106 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xb25cc49a1efbff801535b30d9e87c0750ed028746a147626cff23bbfeaab4a47a056b45e6d795bf633edbf39e8d92315859f1f1c679f205e9a51ec605745cd34807653bef3cc2b37359cbdcfa43450fa1139dacfad9d35cd0150f77adb916c59ff9e3fde273bf5d9b4c4ab0ed34075fab5f293e19db4e3f48b7b13e32b7ece20b876f9be662eda589a8f098de1cd9e1c85ebb593c9271c58a997ba1cb5082d45a3c925bbe3bdcbd5f54942b5242e6a372b77fc7659b31bd0657943a4090e59137536063e6501fd9717168e08baf58427fd1162a1ea35c0568669a2550f4c76b0d83ac8db5ce919f39b96ec4654733bca0895e405f9f8b52e7400558749f405eebd923ffea26dce7745616d77889503ba440097a11ec174937b7a67580c367300eb192e643b6f8c919534d355ae9ab5f3fcf37b0b2142b46f3c1ca42834b1714ad3d7deed5cadb2d623728b7d7ac5737844c5f9109273483419a3eaeb845b350ba6e2c2abd3b739cfdac8305e2cdccd2ec2740b92883969ad21ce2121906c4d67d22e5b5b64e9b57a9ff18b994f6f29282bd152b5a9e23cae3b80f16539897971d91bc47ced1ed5ee7a16b6742229970e8d : ℤ) + 5 = 0xb25cc49a1efbff801535b30d9e87c0750ed028746a147626cff23bbfeaab4a47a056b45e6d795bf633edbf39e8d92315859f1f1c679f205e9a51ec605745cd34807653bef3cc2b37359cbdcfa43450fa1139dacfad9d35cd0150f77adb916c59ff9e3fde273bf5d9b4c4ab0ed34075fab5f293e19db4e3f48b7b13e32b7ece20b876f9be662eda589a8f098de1cd9e1c85ebb593c9271c58a997ba1cb5082d45a3c925bbe3bdcbd5f54942b5242e6a372b77fc7659b31bd0657943a4090e59137536063e6501fd9717168e08baf58427fd1162a1ea35c0568669a2550f4c76b0d83ac8db5ce919f39b96ec4654733bca0895e405f9f8b52e7400558749f405eebd923ffea26dce7745616d77889503ba440097a11ec174937b7a67580c367300eb192e643b6f8c919534d355ae9ab5f3fcf37b0b2142b46f3c1ca42834b1714ad3d7deed5cadb2d623728b7d7ac5737844c5f9109273483419a3eaeb845b350ba6e2c2abd3b739cfdac8305e2cdccd2ec2740b92883969ad21ce2121906c4d67d22e5b5b64e9b57a9ff18b994f6f29282bd152b5a9e23cae3b80f16539897971d91bc47ced1ed5ee7a16b6742229970e92 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0107 :
    betaHardy (catalogLo (106 : Fin 1000)) * betaHardy (catalogHi (106 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
