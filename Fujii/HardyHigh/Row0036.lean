import Fujii.HardyHigh.Row0036Part00
import Fujii.HardyHigh.Row0036Part01
import Fujii.HardyHigh.Row0036Part02
import Fujii.HardyHigh.Row0036Part03
import Fujii.HardyHigh.Row0036Part04
import Fujii.HardyHigh.Row0036Part05
import Fujii.HardyHigh.Row0036Part06
import Fujii.HardyHigh.Row0036Part07
import Fujii.HardyHigh.Row0036Part08
import Fujii.HardyHigh.Row0036Part09
import Fujii.HardyHigh.Row0036Part10
import Fujii.HardyHigh.Row0036Part11
import Fujii.HardyHigh.Row0036Part12
import Fujii.HardyHigh.Row0036Part13
import Fujii.HardyHigh.Row0036Part14
import Fujii.HardyHigh.Row0036Part15
import Fujii.HardyHigh.Row0036Part16
import Fujii.HardyHigh.Row0036Part17
import Fujii.HardyHigh.Row0036Part18
import Fujii.HardyHigh.Row0036Part19
import Fujii.HardyHigh.Row0036Part20
import Fujii.HardyHigh.Row0036Part21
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
  ⟨highNodesPart00, Row0036Part00.lo⟩,
  ⟨highNodesPart01, Row0036Part01.lo⟩,
  ⟨highNodesPart02, Row0036Part02.lo⟩,
  ⟨highNodesPart03, Row0036Part03.lo⟩,
  ⟨highNodesPart04, Row0036Part04.lo⟩,
  ⟨highNodesPart05, Row0036Part05.lo⟩,
  ⟨highNodesPart06, Row0036Part06.lo⟩,
  ⟨highNodesPart07, Row0036Part07.lo⟩,
  ⟨highNodesPart08, Row0036Part08.lo⟩,
  ⟨highNodesPart09, Row0036Part09.lo⟩,
  ⟨highNodesPart10, Row0036Part10.lo⟩,
  ⟨highNodesPart11, Row0036Part11.lo⟩,
  ⟨highNodesPart12, Row0036Part12.lo⟩,
  ⟨highNodesPart13, Row0036Part13.lo⟩,
  ⟨highNodesPart14, Row0036Part14.lo⟩,
  ⟨highNodesPart15, Row0036Part15.lo⟩,
  ⟨highNodesPart16, Row0036Part16.lo⟩,
  ⟨highNodesPart17, Row0036Part17.lo⟩,
  ⟨highNodesPart18, Row0036Part18.lo⟩,
  ⟨highNodesPart19, Row0036Part19.lo⟩,
  ⟨highNodesPart20, Row0036Part20.lo⟩,
  ⟨highNodesPart21, Row0036Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x4cb240ed3ed52e72deb99d1c59b9c30ef0b600b898f4c53ed4b8734c8a5798b78bf3d424c1f0c3ac0860a768a422126411f82e23ec9857d1e27e2eac71edfeb4b760bdc79d961116cdab9b2ae6c16ddbad341bddb252ee6a9da527746809e851992e095271bca25272891ed2e087ca8c94c1379902fbf4814884faefcf49f1d15f5295fef21a18aa683c19819790b3de4a463e14b7669d13d70643bf2a4d5dcbe68579d60263d5716ef2e8936b5a0493f1d8992ab69df1b9803956728775efd2db55024fc3df4d459cdbc6f0ce9cebe318d87e1c0007e904a34b4a6f4ef60ee2d9996d70a458a2dee897d02459c09ca6e9d2e4dc169641c309e707fd2e61702a7351ad64372d229e663ca86ddd6f1d8b0aba10f12b8efb4dfed9490acc721406869c592b398e226a7aa52b120e90b90428d24b1f15ae2e763fb6b569ec6fe94a6bead06d8a59364801849f516788bc0e91f3c5201c843d4301819a51333ee95d95896f302b26f9ae65a4fbb622f5bbafd9cb8067d02ffef026b0a2adc25004d2bb6d035ca172eac2e95254a39a0ae218b6af606f1c084f3c724c343838a4611c9d8e666de8bb4fff4c4b3a030550815601 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0036Part00.lo_sum,
    Row0036Part01.lo_sum,
    Row0036Part02.lo_sum,
    Row0036Part03.lo_sum,
    Row0036Part04.lo_sum,
    Row0036Part05.lo_sum,
    Row0036Part06.lo_sum,
    Row0036Part07.lo_sum,
    Row0036Part08.lo_sum,
    Row0036Part09.lo_sum,
    Row0036Part10.lo_sum,
    Row0036Part11.lo_sum,
    Row0036Part12.lo_sum,
    Row0036Part13.lo_sum,
    Row0036Part14.lo_sum,
    Row0036Part15.lo_sum,
    Row0036Part16.lo_sum,
    Row0036Part17.lo_sum,
    Row0036Part18.lo_sum,
    Row0036Part19.lo_sum,
    Row0036Part20.lo_sum,
    Row0036Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0036Part00.hi⟩,
  ⟨highNodesPart01, Row0036Part01.hi⟩,
  ⟨highNodesPart02, Row0036Part02.hi⟩,
  ⟨highNodesPart03, Row0036Part03.hi⟩,
  ⟨highNodesPart04, Row0036Part04.hi⟩,
  ⟨highNodesPart05, Row0036Part05.hi⟩,
  ⟨highNodesPart06, Row0036Part06.hi⟩,
  ⟨highNodesPart07, Row0036Part07.hi⟩,
  ⟨highNodesPart08, Row0036Part08.hi⟩,
  ⟨highNodesPart09, Row0036Part09.hi⟩,
  ⟨highNodesPart10, Row0036Part10.hi⟩,
  ⟨highNodesPart11, Row0036Part11.hi⟩,
  ⟨highNodesPart12, Row0036Part12.hi⟩,
  ⟨highNodesPart13, Row0036Part13.hi⟩,
  ⟨highNodesPart14, Row0036Part14.hi⟩,
  ⟨highNodesPart15, Row0036Part15.hi⟩,
  ⟨highNodesPart16, Row0036Part16.hi⟩,
  ⟨highNodesPart17, Row0036Part17.hi⟩,
  ⟨highNodesPart18, Row0036Part18.hi⟩,
  ⟨highNodesPart19, Row0036Part19.hi⟩,
  ⟨highNodesPart20, Row0036Part20.hi⟩,
  ⟨highNodesPart21, Row0036Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x4cb240ed3ed52e72deb99d1c59b9c30ef0b600b898f4c53ed4b8734c8a5798b78bf3d424c1f0c3ac0860a768a422126411f82e23ec9857d1e27e2eac71edfeb4b760bdc79d961116cdab9b2ae6c16ddbad341bddb252ee6a9da527746809e851992e095271bca25272891ed2e087ca8c94c1379902fbf4814884faefcf49f1d15f5295fef21a18aa683c19819790b3de4a463e14b7669d13d70643bf2a4d5dcbe68579d60263d5716ef2e8936b5a0493f1d8992ab69df1b9803956728775efd2db55024fc3df4d459cdbc6f0ce9cebe318d87e1c0007e904a34b4a6f4ef60ee2d9996d70a458a2dee897d02459c09ca6e9d2e4dc169641c309e707fd2e61702a7351ad64372d229e663ca86ddd6f1d8b0aba10f12b8efb4dfed9490acc721406869c592b398e226a7aa52b120e90b90428d24b1f15ae2e763fb6b569ec6fe94a6bead06d8a59364801849f516788bc0e91f3c5201c843d4301819a51333ee95d95896f302b26f9ae65a4fbb622f5bbafd9cb8067d02ffef026b0a2adc25004d2bb6d035ca172eac2e95254a39a0ae218b6af606f1c084f3c724c343838a4611c9d8e666de8bb4fff4c4b3a030550815606 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0036Part00.hi_sum,
    Row0036Part01.hi_sum,
    Row0036Part02.hi_sum,
    Row0036Part03.hi_sum,
    Row0036Part04.hi_sum,
    Row0036Part05.hi_sum,
    Row0036Part06.hi_sum,
    Row0036Part07.hi_sum,
    Row0036Part08.hi_sum,
    Row0036Part09.hi_sum,
    Row0036Part10.hi_sum,
    Row0036Part11.hi_sum,
    Row0036Part12.hi_sum,
    Row0036Part13.hi_sum,
    Row0036Part14.hi_sum,
    Row0036Part15.hi_sum,
    Row0036Part16.hi_sum,
    Row0036Part17.hi_sum,
    Row0036Part18.hi_sum,
    Row0036Part19.hi_sum,
    Row0036Part20.hi_sum,
    Row0036Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (35 : Fin 1000) = true := by
  have hlo : (rowAt (35 : Fin 1000).val).lo = 0x4cb240ed3ed52e72deb99d1c59b9c30ef0b600b898f4c53ed4b8734c8a5798b78bf3d424c1f0c3ac0860a768a422126411f82e23ec9857d1e27e2eac71edfeb4b760bdc79d961116cdab9b2ae6c16ddbad341bddb252ee6a9da527746809e851992e095271bca25272891ed2e087ca8c94c1379902fbf4814884faefcf49f1d15f5295fef21a18aa683c19819790b3de4a463e14b7669d13d70643bf2a4d5dcbe68579d60263d5716ef2e8936b5a0493f1d8992ab69df1b9803956728775efd2db55024fc3df4d459cdbc6f0ce9cebe318d87e1c0007e904a34b4a6f4ef60ee2d9996d70a458a2dee897d02459c09ca6e9d2e4dc169641c309e707fd2e61702a7351ad64372d229e663ca86ddd6f1d8b0aba10f12b8efb4dfed9490acc721406869c592b398e226a7aa52b120e90b90428d24b1f15ae2e763fb6b569ec6fe94a6bead06d8a59364801849f516788bc0e91f3c5201c843d4301819a51333ee95d95896f302b26f9ae65a4fbb622f5bbafd9cb8067d02ffef026b0a2adc25004d2bb6d035ca172eac2e95254a39a0ae218b6af606f1c084f3c724c343838a4611c9d8e666de8bb4fff4c4b3a030550815601 := by decide +kernel
  have hden : bracketDen (focusAt (35 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x4cb240ed3ed52e72deb99d1c59b9c30ef0b600b898f4c53ed4b8734c8a5798b78bf3d424c1f0c3ac0860a768a422126411f82e23ec9857d1e27e2eac71edfeb4b760bdc79d961116cdab9b2ae6c16ddbad341bddb252ee6a9da527746809e851992e095271bca25272891ed2e087ca8c94c1379902fbf4814884faefcf49f1d15f5295fef21a18aa683c19819790b3de4a463e14b7669d13d70643bf2a4d5dcbe68579d60263d5716ef2e8936b5a0493f1d8992ab69df1b9803956728775efd2db55024fc3df4d459cdbc6f0ce9cebe318d87e1c0007e904a34b4a6f4ef60ee2d9996d70a458a2dee897d02459c09ca6e9d2e4dc169641c309e707fd2e61702a7351ad64372d229e663ca86ddd6f1d8b0aba10f12b8efb4dfed9490acc721406869c592b398e226a7aa52b120e90b90428d24b1f15ae2e763fb6b569ec6fe94a6bead06d8a59364801849f516788bc0e91f3c5201c843d4301819a51333ee95d95896f302b26f9ae65a4fbb622f5bbafd9cb8067d02ffef026b0a2adc25004d2bb6d035ca172eac2e95254a39a0ae218b6af606f1c084f3c724c343838a4611c9d8e666de8bb4fff4c4b3a030550815601 : ℤ) + 5 = 0x4cb240ed3ed52e72deb99d1c59b9c30ef0b600b898f4c53ed4b8734c8a5798b78bf3d424c1f0c3ac0860a768a422126411f82e23ec9857d1e27e2eac71edfeb4b760bdc79d961116cdab9b2ae6c16ddbad341bddb252ee6a9da527746809e851992e095271bca25272891ed2e087ca8c94c1379902fbf4814884faefcf49f1d15f5295fef21a18aa683c19819790b3de4a463e14b7669d13d70643bf2a4d5dcbe68579d60263d5716ef2e8936b5a0493f1d8992ab69df1b9803956728775efd2db55024fc3df4d459cdbc6f0ce9cebe318d87e1c0007e904a34b4a6f4ef60ee2d9996d70a458a2dee897d02459c09ca6e9d2e4dc169641c309e707fd2e61702a7351ad64372d229e663ca86ddd6f1d8b0aba10f12b8efb4dfed9490acc721406869c592b398e226a7aa52b120e90b90428d24b1f15ae2e763fb6b569ec6fe94a6bead06d8a59364801849f516788bc0e91f3c5201c843d4301819a51333ee95d95896f302b26f9ae65a4fbb622f5bbafd9cb8067d02ffef026b0a2adc25004d2bb6d035ca172eac2e95254a39a0ae218b6af606f1c084f3c724c343838a4611c9d8e666de8bb4fff4c4b3a030550815606 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0036 :
    betaHardy (catalogLo (35 : Fin 1000)) * betaHardy (catalogHi (35 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
