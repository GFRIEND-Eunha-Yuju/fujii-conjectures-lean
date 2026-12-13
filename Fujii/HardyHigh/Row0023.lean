import Fujii.HardyHigh.Row0023Part00
import Fujii.HardyHigh.Row0023Part01
import Fujii.HardyHigh.Row0023Part02
import Fujii.HardyHigh.Row0023Part03
import Fujii.HardyHigh.Row0023Part04
import Fujii.HardyHigh.Row0023Part05
import Fujii.HardyHigh.Row0023Part06
import Fujii.HardyHigh.Row0023Part07
import Fujii.HardyHigh.Row0023Part08
import Fujii.HardyHigh.Row0023Part09
import Fujii.HardyHigh.Row0023Part10
import Fujii.HardyHigh.Row0023Part11
import Fujii.HardyHigh.Row0023Part12
import Fujii.HardyHigh.Row0023Part13
import Fujii.HardyHigh.Row0023Part14
import Fujii.HardyHigh.Row0023Part15
import Fujii.HardyHigh.Row0023Part16
import Fujii.HardyHigh.Row0023Part17
import Fujii.HardyHigh.Row0023Part18
import Fujii.HardyHigh.Row0023Part19
import Fujii.HardyHigh.Row0023Part20
import Fujii.HardyHigh.Row0023Part21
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
  ⟨highNodesPart00, Row0023Part00.lo⟩,
  ⟨highNodesPart01, Row0023Part01.lo⟩,
  ⟨highNodesPart02, Row0023Part02.lo⟩,
  ⟨highNodesPart03, Row0023Part03.lo⟩,
  ⟨highNodesPart04, Row0023Part04.lo⟩,
  ⟨highNodesPart05, Row0023Part05.lo⟩,
  ⟨highNodesPart06, Row0023Part06.lo⟩,
  ⟨highNodesPart07, Row0023Part07.lo⟩,
  ⟨highNodesPart08, Row0023Part08.lo⟩,
  ⟨highNodesPart09, Row0023Part09.lo⟩,
  ⟨highNodesPart10, Row0023Part10.lo⟩,
  ⟨highNodesPart11, Row0023Part11.lo⟩,
  ⟨highNodesPart12, Row0023Part12.lo⟩,
  ⟨highNodesPart13, Row0023Part13.lo⟩,
  ⟨highNodesPart14, Row0023Part14.lo⟩,
  ⟨highNodesPart15, Row0023Part15.lo⟩,
  ⟨highNodesPart16, Row0023Part16.lo⟩,
  ⟨highNodesPart17, Row0023Part17.lo⟩,
  ⟨highNodesPart18, Row0023Part18.lo⟩,
  ⟨highNodesPart19, Row0023Part19.lo⟩,
  ⟨highNodesPart20, Row0023Part20.lo⟩,
  ⟨highNodesPart21, Row0023Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x37447dbc8289abbc13c4a5fb81166dd9d9eb0d468a637435fdd27a6e714bb9cf8b036a7454eaff80b9f61cb52f93f5c637a9fc76250d394cbb647720cc76803b90840a81a01b7f9607053d836a43f2e9a29e66b399f8bbf582d3760df68a45ef9834a20fc288ee2a4ffc7e2b0d22944796b6c2834e84f3de371d878040861413431bee6d97b1978516e5cab222fd442c77748cd64581ea684d7038a0ccfb4eed46e4d4225d4627b9f2b63585337a5d62b0bea1c0fd18702bf5282bfd4867d0019741ee248327415fc2db1bb812b000649eea3bac36f74a7da3a31456d92bd04d83a3155d7bfdb3898e0fc917527f61f210751e1f343afd0e36cb3506563c03b8e28b6572b2f49716e7eaa30cb5e08b93c23b5d5f356429d9abe55b2ab4b37fd9604473f66922c180421a0feef993bc68aa9664b3f79b8e9ab75a247c5bb7c494ec0c1d5106cdfba2b4fd30d05415498a4737473d79c5fb87ab99562d58a0d4f8b87dfd27275632c86f87edf5825d29826148b9107151e2ad5384f766c799b1f2981969a9a78fa34cba8dec3043f5fc9cceaa9b5744a56e18433683211b470f4c69ffdf6ad275bef2fe312838f32de33403 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0023Part00.lo_sum,
    Row0023Part01.lo_sum,
    Row0023Part02.lo_sum,
    Row0023Part03.lo_sum,
    Row0023Part04.lo_sum,
    Row0023Part05.lo_sum,
    Row0023Part06.lo_sum,
    Row0023Part07.lo_sum,
    Row0023Part08.lo_sum,
    Row0023Part09.lo_sum,
    Row0023Part10.lo_sum,
    Row0023Part11.lo_sum,
    Row0023Part12.lo_sum,
    Row0023Part13.lo_sum,
    Row0023Part14.lo_sum,
    Row0023Part15.lo_sum,
    Row0023Part16.lo_sum,
    Row0023Part17.lo_sum,
    Row0023Part18.lo_sum,
    Row0023Part19.lo_sum,
    Row0023Part20.lo_sum,
    Row0023Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0023Part00.hi⟩,
  ⟨highNodesPart01, Row0023Part01.hi⟩,
  ⟨highNodesPart02, Row0023Part02.hi⟩,
  ⟨highNodesPart03, Row0023Part03.hi⟩,
  ⟨highNodesPart04, Row0023Part04.hi⟩,
  ⟨highNodesPart05, Row0023Part05.hi⟩,
  ⟨highNodesPart06, Row0023Part06.hi⟩,
  ⟨highNodesPart07, Row0023Part07.hi⟩,
  ⟨highNodesPart08, Row0023Part08.hi⟩,
  ⟨highNodesPart09, Row0023Part09.hi⟩,
  ⟨highNodesPart10, Row0023Part10.hi⟩,
  ⟨highNodesPart11, Row0023Part11.hi⟩,
  ⟨highNodesPart12, Row0023Part12.hi⟩,
  ⟨highNodesPart13, Row0023Part13.hi⟩,
  ⟨highNodesPart14, Row0023Part14.hi⟩,
  ⟨highNodesPart15, Row0023Part15.hi⟩,
  ⟨highNodesPart16, Row0023Part16.hi⟩,
  ⟨highNodesPart17, Row0023Part17.hi⟩,
  ⟨highNodesPart18, Row0023Part18.hi⟩,
  ⟨highNodesPart19, Row0023Part19.hi⟩,
  ⟨highNodesPart20, Row0023Part20.hi⟩,
  ⟨highNodesPart21, Row0023Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x37447dbc8289abbc13c4a5fb81166dd9d9eb0d468a637435fdd27a6e714bb9cf8b036a7454eaff80b9f61cb52f93f5c637a9fc76250d394cbb647720cc76803b90840a81a01b7f9607053d836a43f2e9a29e66b399f8bbf582d3760df68a45ef9834a20fc288ee2a4ffc7e2b0d22944796b6c2834e84f3de371d878040861413431bee6d97b1978516e5cab222fd442c77748cd64581ea684d7038a0ccfb4eed46e4d4225d4627b9f2b63585337a5d62b0bea1c0fd18702bf5282bfd4867d0019741ee248327415fc2db1bb812b000649eea3bac36f74a7da3a31456d92bd04d83a3155d7bfdb3898e0fc917527f61f210751e1f343afd0e36cb3506563c03b8e28b6572b2f49716e7eaa30cb5e08b93c23b5d5f356429d9abe55b2ab4b37fd9604473f66922c180421a0feef993bc68aa9664b3f79b8e9ab75a247c5bb7c494ec0c1d5106cdfba2b4fd30d05415498a4737473d79c5fb87ab99562d58a0d4f8b87dfd27275632c86f87edf5825d29826148b9107151e2ad5384f766c799b1f2981969a9a78fa34cba8dec3043f5fc9cceaa9b5744a56e18433683211b470f4c69ffdf6ad275bef2fe312838f32de33408 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0023Part00.hi_sum,
    Row0023Part01.hi_sum,
    Row0023Part02.hi_sum,
    Row0023Part03.hi_sum,
    Row0023Part04.hi_sum,
    Row0023Part05.hi_sum,
    Row0023Part06.hi_sum,
    Row0023Part07.hi_sum,
    Row0023Part08.hi_sum,
    Row0023Part09.hi_sum,
    Row0023Part10.hi_sum,
    Row0023Part11.hi_sum,
    Row0023Part12.hi_sum,
    Row0023Part13.hi_sum,
    Row0023Part14.hi_sum,
    Row0023Part15.hi_sum,
    Row0023Part16.hi_sum,
    Row0023Part17.hi_sum,
    Row0023Part18.hi_sum,
    Row0023Part19.hi_sum,
    Row0023Part20.hi_sum,
    Row0023Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (22 : Fin 1000) = true := by
  have hlo : (rowAt (22 : Fin 1000).val).lo = 0x37447dbc8289abbc13c4a5fb81166dd9d9eb0d468a637435fdd27a6e714bb9cf8b036a7454eaff80b9f61cb52f93f5c637a9fc76250d394cbb647720cc76803b90840a81a01b7f9607053d836a43f2e9a29e66b399f8bbf582d3760df68a45ef9834a20fc288ee2a4ffc7e2b0d22944796b6c2834e84f3de371d878040861413431bee6d97b1978516e5cab222fd442c77748cd64581ea684d7038a0ccfb4eed46e4d4225d4627b9f2b63585337a5d62b0bea1c0fd18702bf5282bfd4867d0019741ee248327415fc2db1bb812b000649eea3bac36f74a7da3a31456d92bd04d83a3155d7bfdb3898e0fc917527f61f210751e1f343afd0e36cb3506563c03b8e28b6572b2f49716e7eaa30cb5e08b93c23b5d5f356429d9abe55b2ab4b37fd9604473f66922c180421a0feef993bc68aa9664b3f79b8e9ab75a247c5bb7c494ec0c1d5106cdfba2b4fd30d05415498a4737473d79c5fb87ab99562d58a0d4f8b87dfd27275632c86f87edf5825d29826148b9107151e2ad5384f766c799b1f2981969a9a78fa34cba8dec3043f5fc9cceaa9b5744a56e18433683211b470f4c69ffdf6ad275bef2fe312838f32de33403 := by decide +kernel
  have hden : bracketDen (focusAt (22 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x37447dbc8289abbc13c4a5fb81166dd9d9eb0d468a637435fdd27a6e714bb9cf8b036a7454eaff80b9f61cb52f93f5c637a9fc76250d394cbb647720cc76803b90840a81a01b7f9607053d836a43f2e9a29e66b399f8bbf582d3760df68a45ef9834a20fc288ee2a4ffc7e2b0d22944796b6c2834e84f3de371d878040861413431bee6d97b1978516e5cab222fd442c77748cd64581ea684d7038a0ccfb4eed46e4d4225d4627b9f2b63585337a5d62b0bea1c0fd18702bf5282bfd4867d0019741ee248327415fc2db1bb812b000649eea3bac36f74a7da3a31456d92bd04d83a3155d7bfdb3898e0fc917527f61f210751e1f343afd0e36cb3506563c03b8e28b6572b2f49716e7eaa30cb5e08b93c23b5d5f356429d9abe55b2ab4b37fd9604473f66922c180421a0feef993bc68aa9664b3f79b8e9ab75a247c5bb7c494ec0c1d5106cdfba2b4fd30d05415498a4737473d79c5fb87ab99562d58a0d4f8b87dfd27275632c86f87edf5825d29826148b9107151e2ad5384f766c799b1f2981969a9a78fa34cba8dec3043f5fc9cceaa9b5744a56e18433683211b470f4c69ffdf6ad275bef2fe312838f32de33403 : ℤ) + 5 = 0x37447dbc8289abbc13c4a5fb81166dd9d9eb0d468a637435fdd27a6e714bb9cf8b036a7454eaff80b9f61cb52f93f5c637a9fc76250d394cbb647720cc76803b90840a81a01b7f9607053d836a43f2e9a29e66b399f8bbf582d3760df68a45ef9834a20fc288ee2a4ffc7e2b0d22944796b6c2834e84f3de371d878040861413431bee6d97b1978516e5cab222fd442c77748cd64581ea684d7038a0ccfb4eed46e4d4225d4627b9f2b63585337a5d62b0bea1c0fd18702bf5282bfd4867d0019741ee248327415fc2db1bb812b000649eea3bac36f74a7da3a31456d92bd04d83a3155d7bfdb3898e0fc917527f61f210751e1f343afd0e36cb3506563c03b8e28b6572b2f49716e7eaa30cb5e08b93c23b5d5f356429d9abe55b2ab4b37fd9604473f66922c180421a0feef993bc68aa9664b3f79b8e9ab75a247c5bb7c494ec0c1d5106cdfba2b4fd30d05415498a4737473d79c5fb87ab99562d58a0d4f8b87dfd27275632c86f87edf5825d29826148b9107151e2ad5384f766c799b1f2981969a9a78fa34cba8dec3043f5fc9cceaa9b5744a56e18433683211b470f4c69ffdf6ad275bef2fe312838f32de33408 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0023 :
    betaHardy (catalogLo (22 : Fin 1000)) * betaHardy (catalogHi (22 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
