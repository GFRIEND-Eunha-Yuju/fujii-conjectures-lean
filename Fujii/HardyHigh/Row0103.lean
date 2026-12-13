import Fujii.HardyHigh.Row0103Part00
import Fujii.HardyHigh.Row0103Part01
import Fujii.HardyHigh.Row0103Part02
import Fujii.HardyHigh.Row0103Part03
import Fujii.HardyHigh.Row0103Part04
import Fujii.HardyHigh.Row0103Part05
import Fujii.HardyHigh.Row0103Part06
import Fujii.HardyHigh.Row0103Part07
import Fujii.HardyHigh.Row0103Part08
import Fujii.HardyHigh.Row0103Part09
import Fujii.HardyHigh.Row0103Part10
import Fujii.HardyHigh.Row0103Part11
import Fujii.HardyHigh.Row0103Part12
import Fujii.HardyHigh.Row0103Part13
import Fujii.HardyHigh.Row0103Part14
import Fujii.HardyHigh.Row0103Part15
import Fujii.HardyHigh.Row0103Part16
import Fujii.HardyHigh.Row0103Part17
import Fujii.HardyHigh.Row0103Part18
import Fujii.HardyHigh.Row0103Part19
import Fujii.HardyHigh.Row0103Part20
import Fujii.HardyHigh.Row0103Part21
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
  ⟨highNodesPart00, Row0103Part00.lo⟩,
  ⟨highNodesPart01, Row0103Part01.lo⟩,
  ⟨highNodesPart02, Row0103Part02.lo⟩,
  ⟨highNodesPart03, Row0103Part03.lo⟩,
  ⟨highNodesPart04, Row0103Part04.lo⟩,
  ⟨highNodesPart05, Row0103Part05.lo⟩,
  ⟨highNodesPart06, Row0103Part06.lo⟩,
  ⟨highNodesPart07, Row0103Part07.lo⟩,
  ⟨highNodesPart08, Row0103Part08.lo⟩,
  ⟨highNodesPart09, Row0103Part09.lo⟩,
  ⟨highNodesPart10, Row0103Part10.lo⟩,
  ⟨highNodesPart11, Row0103Part11.lo⟩,
  ⟨highNodesPart12, Row0103Part12.lo⟩,
  ⟨highNodesPart13, Row0103Part13.lo⟩,
  ⟨highNodesPart14, Row0103Part14.lo⟩,
  ⟨highNodesPart15, Row0103Part15.lo⟩,
  ⟨highNodesPart16, Row0103Part16.lo⟩,
  ⟨highNodesPart17, Row0103Part17.lo⟩,
  ⟨highNodesPart18, Row0103Part18.lo⟩,
  ⟨highNodesPart19, Row0103Part19.lo⟩,
  ⟨highNodesPart20, Row0103Part20.lo⟩,
  ⟨highNodesPart21, Row0103Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xad71670f9e05210ca9d387ca3fe5a4ea067d3d12a7e211f661da47ba4ee901e9380d80c224f1a6715904fd4ec985ab84454a10b4ec1a38256d79e4cfccd25b3bd489b6111e92040d26c130117b0fae8bf519a0bae0065b1f369b156136e40d9568f6b4f649e19044d8d539e4c3efd9b82cb3dc3c5813d68293360fc0e1542604fcef5169dbbc6f7b63dc7266bd36cc4e183627388395015ad61837f687eb27074bb18dcdabb7291e690a768c403b79d40d3a961ae7b5f315942d29dc1b33d1f72e8d9c8d4a7478355a24f07bae84662b90dc86da2a6a079ebb2bf7e0fe361827a5316fdead9f029c6a0619a787d9d5c94699b19921568e54e4ae35d00a4d2f67f51e98d5bf99feeaaae5df5c26c3855371d99670aa933fc61fae7d124d5b317947bd2577121159b74d8ab73904ee98a9884d30ab33c959e825e4770eae45406dec7443388c27ad33880bd6d05ab1d8031b6536d4c121201e91ca02885237fb62c671139e6e666a88080026c231cad28bb3598ec61e7e39e217a06b14df69148bf1fe884b2d1ecacca2bfe6964a0e7b290c1bc45543d262547a4170bacaad0557ec4e4c9ec9ebc6d2f47cfa7376161bb469 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0103Part00.lo_sum,
    Row0103Part01.lo_sum,
    Row0103Part02.lo_sum,
    Row0103Part03.lo_sum,
    Row0103Part04.lo_sum,
    Row0103Part05.lo_sum,
    Row0103Part06.lo_sum,
    Row0103Part07.lo_sum,
    Row0103Part08.lo_sum,
    Row0103Part09.lo_sum,
    Row0103Part10.lo_sum,
    Row0103Part11.lo_sum,
    Row0103Part12.lo_sum,
    Row0103Part13.lo_sum,
    Row0103Part14.lo_sum,
    Row0103Part15.lo_sum,
    Row0103Part16.lo_sum,
    Row0103Part17.lo_sum,
    Row0103Part18.lo_sum,
    Row0103Part19.lo_sum,
    Row0103Part20.lo_sum,
    Row0103Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0103Part00.hi⟩,
  ⟨highNodesPart01, Row0103Part01.hi⟩,
  ⟨highNodesPart02, Row0103Part02.hi⟩,
  ⟨highNodesPart03, Row0103Part03.hi⟩,
  ⟨highNodesPart04, Row0103Part04.hi⟩,
  ⟨highNodesPart05, Row0103Part05.hi⟩,
  ⟨highNodesPart06, Row0103Part06.hi⟩,
  ⟨highNodesPart07, Row0103Part07.hi⟩,
  ⟨highNodesPart08, Row0103Part08.hi⟩,
  ⟨highNodesPart09, Row0103Part09.hi⟩,
  ⟨highNodesPart10, Row0103Part10.hi⟩,
  ⟨highNodesPart11, Row0103Part11.hi⟩,
  ⟨highNodesPart12, Row0103Part12.hi⟩,
  ⟨highNodesPart13, Row0103Part13.hi⟩,
  ⟨highNodesPart14, Row0103Part14.hi⟩,
  ⟨highNodesPart15, Row0103Part15.hi⟩,
  ⟨highNodesPart16, Row0103Part16.hi⟩,
  ⟨highNodesPart17, Row0103Part17.hi⟩,
  ⟨highNodesPart18, Row0103Part18.hi⟩,
  ⟨highNodesPart19, Row0103Part19.hi⟩,
  ⟨highNodesPart20, Row0103Part20.hi⟩,
  ⟨highNodesPart21, Row0103Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xad71670f9e05210ca9d387ca3fe5a4ea067d3d12a7e211f661da47ba4ee901e9380d80c224f1a6715904fd4ec985ab84454a10b4ec1a38256d79e4cfccd25b3bd489b6111e92040d26c130117b0fae8bf519a0bae0065b1f369b156136e40d9568f6b4f649e19044d8d539e4c3efd9b82cb3dc3c5813d68293360fc0e1542604fcef5169dbbc6f7b63dc7266bd36cc4e183627388395015ad61837f687eb27074bb18dcdabb7291e690a768c403b79d40d3a961ae7b5f315942d29dc1b33d1f72e8d9c8d4a7478355a24f07bae84662b90dc86da2a6a079ebb2bf7e0fe361827a5316fdead9f029c6a0619a787d9d5c94699b19921568e54e4ae35d00a4d2f67f51e98d5bf99feeaaae5df5c26c3855371d99670aa933fc61fae7d124d5b317947bd2577121159b74d8ab73904ee98a9884d30ab33c959e825e4770eae45406dec7443388c27ad33880bd6d05ab1d8031b6536d4c121201e91ca02885237fb62c671139e6e666a88080026c231cad28bb3598ec61e7e39e217a06b14df69148bf1fe884b2d1ecacca2bfe6964a0e7b290c1bc45543d262547a4170bacaad0557ec4e4c9ec9ebc6d2f47cfa7376161bb46e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0103Part00.hi_sum,
    Row0103Part01.hi_sum,
    Row0103Part02.hi_sum,
    Row0103Part03.hi_sum,
    Row0103Part04.hi_sum,
    Row0103Part05.hi_sum,
    Row0103Part06.hi_sum,
    Row0103Part07.hi_sum,
    Row0103Part08.hi_sum,
    Row0103Part09.hi_sum,
    Row0103Part10.hi_sum,
    Row0103Part11.hi_sum,
    Row0103Part12.hi_sum,
    Row0103Part13.hi_sum,
    Row0103Part14.hi_sum,
    Row0103Part15.hi_sum,
    Row0103Part16.hi_sum,
    Row0103Part17.hi_sum,
    Row0103Part18.hi_sum,
    Row0103Part19.hi_sum,
    Row0103Part20.hi_sum,
    Row0103Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (102 : Fin 1000) = true := by
  have hlo : (rowAt (102 : Fin 1000).val).lo = 0xad71670f9e05210ca9d387ca3fe5a4ea067d3d12a7e211f661da47ba4ee901e9380d80c224f1a6715904fd4ec985ab84454a10b4ec1a38256d79e4cfccd25b3bd489b6111e92040d26c130117b0fae8bf519a0bae0065b1f369b156136e40d9568f6b4f649e19044d8d539e4c3efd9b82cb3dc3c5813d68293360fc0e1542604fcef5169dbbc6f7b63dc7266bd36cc4e183627388395015ad61837f687eb27074bb18dcdabb7291e690a768c403b79d40d3a961ae7b5f315942d29dc1b33d1f72e8d9c8d4a7478355a24f07bae84662b90dc86da2a6a079ebb2bf7e0fe361827a5316fdead9f029c6a0619a787d9d5c94699b19921568e54e4ae35d00a4d2f67f51e98d5bf99feeaaae5df5c26c3855371d99670aa933fc61fae7d124d5b317947bd2577121159b74d8ab73904ee98a9884d30ab33c959e825e4770eae45406dec7443388c27ad33880bd6d05ab1d8031b6536d4c121201e91ca02885237fb62c671139e6e666a88080026c231cad28bb3598ec61e7e39e217a06b14df69148bf1fe884b2d1ecacca2bfe6964a0e7b290c1bc45543d262547a4170bacaad0557ec4e4c9ec9ebc6d2f47cfa7376161bb469 := by decide +kernel
  have hden : bracketDen (focusAt (102 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xad71670f9e05210ca9d387ca3fe5a4ea067d3d12a7e211f661da47ba4ee901e9380d80c224f1a6715904fd4ec985ab84454a10b4ec1a38256d79e4cfccd25b3bd489b6111e92040d26c130117b0fae8bf519a0bae0065b1f369b156136e40d9568f6b4f649e19044d8d539e4c3efd9b82cb3dc3c5813d68293360fc0e1542604fcef5169dbbc6f7b63dc7266bd36cc4e183627388395015ad61837f687eb27074bb18dcdabb7291e690a768c403b79d40d3a961ae7b5f315942d29dc1b33d1f72e8d9c8d4a7478355a24f07bae84662b90dc86da2a6a079ebb2bf7e0fe361827a5316fdead9f029c6a0619a787d9d5c94699b19921568e54e4ae35d00a4d2f67f51e98d5bf99feeaaae5df5c26c3855371d99670aa933fc61fae7d124d5b317947bd2577121159b74d8ab73904ee98a9884d30ab33c959e825e4770eae45406dec7443388c27ad33880bd6d05ab1d8031b6536d4c121201e91ca02885237fb62c671139e6e666a88080026c231cad28bb3598ec61e7e39e217a06b14df69148bf1fe884b2d1ecacca2bfe6964a0e7b290c1bc45543d262547a4170bacaad0557ec4e4c9ec9ebc6d2f47cfa7376161bb469 : ℤ) + 5 = 0xad71670f9e05210ca9d387ca3fe5a4ea067d3d12a7e211f661da47ba4ee901e9380d80c224f1a6715904fd4ec985ab84454a10b4ec1a38256d79e4cfccd25b3bd489b6111e92040d26c130117b0fae8bf519a0bae0065b1f369b156136e40d9568f6b4f649e19044d8d539e4c3efd9b82cb3dc3c5813d68293360fc0e1542604fcef5169dbbc6f7b63dc7266bd36cc4e183627388395015ad61837f687eb27074bb18dcdabb7291e690a768c403b79d40d3a961ae7b5f315942d29dc1b33d1f72e8d9c8d4a7478355a24f07bae84662b90dc86da2a6a079ebb2bf7e0fe361827a5316fdead9f029c6a0619a787d9d5c94699b19921568e54e4ae35d00a4d2f67f51e98d5bf99feeaaae5df5c26c3855371d99670aa933fc61fae7d124d5b317947bd2577121159b74d8ab73904ee98a9884d30ab33c959e825e4770eae45406dec7443388c27ad33880bd6d05ab1d8031b6536d4c121201e91ca02885237fb62c671139e6e666a88080026c231cad28bb3598ec61e7e39e217a06b14df69148bf1fe884b2d1ecacca2bfe6964a0e7b290c1bc45543d262547a4170bacaad0557ec4e4c9ec9ebc6d2f47cfa7376161bb46e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0103 :
    betaHardy (catalogLo (102 : Fin 1000)) * betaHardy (catalogHi (102 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
