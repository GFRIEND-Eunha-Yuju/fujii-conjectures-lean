import Fujii.HardyHigh.Row0085Part00
import Fujii.HardyHigh.Row0085Part01
import Fujii.HardyHigh.Row0085Part02
import Fujii.HardyHigh.Row0085Part03
import Fujii.HardyHigh.Row0085Part04
import Fujii.HardyHigh.Row0085Part05
import Fujii.HardyHigh.Row0085Part06
import Fujii.HardyHigh.Row0085Part07
import Fujii.HardyHigh.Row0085Part08
import Fujii.HardyHigh.Row0085Part09
import Fujii.HardyHigh.Row0085Part10
import Fujii.HardyHigh.Row0085Part11
import Fujii.HardyHigh.Row0085Part12
import Fujii.HardyHigh.Row0085Part13
import Fujii.HardyHigh.Row0085Part14
import Fujii.HardyHigh.Row0085Part15
import Fujii.HardyHigh.Row0085Part16
import Fujii.HardyHigh.Row0085Part17
import Fujii.HardyHigh.Row0085Part18
import Fujii.HardyHigh.Row0085Part19
import Fujii.HardyHigh.Row0085Part20
import Fujii.HardyHigh.Row0085Part21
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
  ⟨highNodesPart00, Row0085Part00.lo⟩,
  ⟨highNodesPart01, Row0085Part01.lo⟩,
  ⟨highNodesPart02, Row0085Part02.lo⟩,
  ⟨highNodesPart03, Row0085Part03.lo⟩,
  ⟨highNodesPart04, Row0085Part04.lo⟩,
  ⟨highNodesPart05, Row0085Part05.lo⟩,
  ⟨highNodesPart06, Row0085Part06.lo⟩,
  ⟨highNodesPart07, Row0085Part07.lo⟩,
  ⟨highNodesPart08, Row0085Part08.lo⟩,
  ⟨highNodesPart09, Row0085Part09.lo⟩,
  ⟨highNodesPart10, Row0085Part10.lo⟩,
  ⟨highNodesPart11, Row0085Part11.lo⟩,
  ⟨highNodesPart12, Row0085Part12.lo⟩,
  ⟨highNodesPart13, Row0085Part13.lo⟩,
  ⟨highNodesPart14, Row0085Part14.lo⟩,
  ⟨highNodesPart15, Row0085Part15.lo⟩,
  ⟨highNodesPart16, Row0085Part16.lo⟩,
  ⟨highNodesPart17, Row0085Part17.lo⟩,
  ⟨highNodesPart18, Row0085Part18.lo⟩,
  ⟨highNodesPart19, Row0085Part19.lo⟩,
  ⟨highNodesPart20, Row0085Part20.lo⟩,
  ⟨highNodesPart21, Row0085Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x95303ec3d47e42d2021b1de6506a38e42a37167bda1f99c007f9fc91e1c88a8f61a29049c671db855606a55fb9fbb91891834cf60d12d996c2573fd0abdca759ea175cdfd5823ffec50344ce8f3e301c448bfe44206bc8fc81e2da85a70a53f4787161c7498098dea60fe157c56d5f1805b854dcb9b645f10883a1c26d36739d40f9ad83a8e936057634d4104a3061cc6ae7b7555ec5b2cad75f5b193c84aa5bb8de604b4e4ac0fbcdbc1561ae482a5ec1db798fad2b50c6c33913fa507313e626871b93f6379a6f8d1968c4fd0cd4756c769bcd2f9d9e5edcb4de68dff9d9775252235b296000cac9e54ae3a7b5a7ea7e80858a5c6b87882270c503ad8f7eb6cacf7217d414a0913cda6015c2f7dab73b937924d7d7a6d0e7fdcc273c4ca454650ceefe38a562a4a4c9ab85887bdde477cff83a73bd5bc1b748407ee22b81e7d17a6fa73477bd85decf717f498030a093f05f6fc3d82b81963bd6e5bacf9c198dacc733f9b5e38bde52219ba5af15074fd4b03679d84cad7e764d7dc433311f10734c9775b75ee07195003a46d49f649d299d83640d2cad89c1836466810f3a82c861fb93427898762f5c975ab86ca0fa (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0085Part00.lo_sum,
    Row0085Part01.lo_sum,
    Row0085Part02.lo_sum,
    Row0085Part03.lo_sum,
    Row0085Part04.lo_sum,
    Row0085Part05.lo_sum,
    Row0085Part06.lo_sum,
    Row0085Part07.lo_sum,
    Row0085Part08.lo_sum,
    Row0085Part09.lo_sum,
    Row0085Part10.lo_sum,
    Row0085Part11.lo_sum,
    Row0085Part12.lo_sum,
    Row0085Part13.lo_sum,
    Row0085Part14.lo_sum,
    Row0085Part15.lo_sum,
    Row0085Part16.lo_sum,
    Row0085Part17.lo_sum,
    Row0085Part18.lo_sum,
    Row0085Part19.lo_sum,
    Row0085Part20.lo_sum,
    Row0085Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0085Part00.hi⟩,
  ⟨highNodesPart01, Row0085Part01.hi⟩,
  ⟨highNodesPart02, Row0085Part02.hi⟩,
  ⟨highNodesPart03, Row0085Part03.hi⟩,
  ⟨highNodesPart04, Row0085Part04.hi⟩,
  ⟨highNodesPart05, Row0085Part05.hi⟩,
  ⟨highNodesPart06, Row0085Part06.hi⟩,
  ⟨highNodesPart07, Row0085Part07.hi⟩,
  ⟨highNodesPart08, Row0085Part08.hi⟩,
  ⟨highNodesPart09, Row0085Part09.hi⟩,
  ⟨highNodesPart10, Row0085Part10.hi⟩,
  ⟨highNodesPart11, Row0085Part11.hi⟩,
  ⟨highNodesPart12, Row0085Part12.hi⟩,
  ⟨highNodesPart13, Row0085Part13.hi⟩,
  ⟨highNodesPart14, Row0085Part14.hi⟩,
  ⟨highNodesPart15, Row0085Part15.hi⟩,
  ⟨highNodesPart16, Row0085Part16.hi⟩,
  ⟨highNodesPart17, Row0085Part17.hi⟩,
  ⟨highNodesPart18, Row0085Part18.hi⟩,
  ⟨highNodesPart19, Row0085Part19.hi⟩,
  ⟨highNodesPart20, Row0085Part20.hi⟩,
  ⟨highNodesPart21, Row0085Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x95303ec3d47e42d2021b1de6506a38e42a37167bda1f99c007f9fc91e1c88a8f61a29049c671db855606a55fb9fbb91891834cf60d12d996c2573fd0abdca759ea175cdfd5823ffec50344ce8f3e301c448bfe44206bc8fc81e2da85a70a53f4787161c7498098dea60fe157c56d5f1805b854dcb9b645f10883a1c26d36739d40f9ad83a8e936057634d4104a3061cc6ae7b7555ec5b2cad75f5b193c84aa5bb8de604b4e4ac0fbcdbc1561ae482a5ec1db798fad2b50c6c33913fa507313e626871b93f6379a6f8d1968c4fd0cd4756c769bcd2f9d9e5edcb4de68dff9d9775252235b296000cac9e54ae3a7b5a7ea7e80858a5c6b87882270c503ad8f7eb6cacf7217d414a0913cda6015c2f7dab73b937924d7d7a6d0e7fdcc273c4ca454650ceefe38a562a4a4c9ab85887bdde477cff83a73bd5bc1b748407ee22b81e7d17a6fa73477bd85decf717f498030a093f05f6fc3d82b81963bd6e5bacf9c198dacc733f9b5e38bde52219ba5af15074fd4b03679d84cad7e764d7dc433311f10734c9775b75ee07195003a46d49f649d299d83640d2cad89c1836466810f3a82c861fb93427898762f5c975ab86ca0ff (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0085Part00.hi_sum,
    Row0085Part01.hi_sum,
    Row0085Part02.hi_sum,
    Row0085Part03.hi_sum,
    Row0085Part04.hi_sum,
    Row0085Part05.hi_sum,
    Row0085Part06.hi_sum,
    Row0085Part07.hi_sum,
    Row0085Part08.hi_sum,
    Row0085Part09.hi_sum,
    Row0085Part10.hi_sum,
    Row0085Part11.hi_sum,
    Row0085Part12.hi_sum,
    Row0085Part13.hi_sum,
    Row0085Part14.hi_sum,
    Row0085Part15.hi_sum,
    Row0085Part16.hi_sum,
    Row0085Part17.hi_sum,
    Row0085Part18.hi_sum,
    Row0085Part19.hi_sum,
    Row0085Part20.hi_sum,
    Row0085Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (84 : Fin 1000) = true := by
  have hlo : (rowAt (84 : Fin 1000).val).lo = 0x95303ec3d47e42d2021b1de6506a38e42a37167bda1f99c007f9fc91e1c88a8f61a29049c671db855606a55fb9fbb91891834cf60d12d996c2573fd0abdca759ea175cdfd5823ffec50344ce8f3e301c448bfe44206bc8fc81e2da85a70a53f4787161c7498098dea60fe157c56d5f1805b854dcb9b645f10883a1c26d36739d40f9ad83a8e936057634d4104a3061cc6ae7b7555ec5b2cad75f5b193c84aa5bb8de604b4e4ac0fbcdbc1561ae482a5ec1db798fad2b50c6c33913fa507313e626871b93f6379a6f8d1968c4fd0cd4756c769bcd2f9d9e5edcb4de68dff9d9775252235b296000cac9e54ae3a7b5a7ea7e80858a5c6b87882270c503ad8f7eb6cacf7217d414a0913cda6015c2f7dab73b937924d7d7a6d0e7fdcc273c4ca454650ceefe38a562a4a4c9ab85887bdde477cff83a73bd5bc1b748407ee22b81e7d17a6fa73477bd85decf717f498030a093f05f6fc3d82b81963bd6e5bacf9c198dacc733f9b5e38bde52219ba5af15074fd4b03679d84cad7e764d7dc433311f10734c9775b75ee07195003a46d49f649d299d83640d2cad89c1836466810f3a82c861fb93427898762f5c975ab86ca0fa := by decide +kernel
  have hden : bracketDen (focusAt (84 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x95303ec3d47e42d2021b1de6506a38e42a37167bda1f99c007f9fc91e1c88a8f61a29049c671db855606a55fb9fbb91891834cf60d12d996c2573fd0abdca759ea175cdfd5823ffec50344ce8f3e301c448bfe44206bc8fc81e2da85a70a53f4787161c7498098dea60fe157c56d5f1805b854dcb9b645f10883a1c26d36739d40f9ad83a8e936057634d4104a3061cc6ae7b7555ec5b2cad75f5b193c84aa5bb8de604b4e4ac0fbcdbc1561ae482a5ec1db798fad2b50c6c33913fa507313e626871b93f6379a6f8d1968c4fd0cd4756c769bcd2f9d9e5edcb4de68dff9d9775252235b296000cac9e54ae3a7b5a7ea7e80858a5c6b87882270c503ad8f7eb6cacf7217d414a0913cda6015c2f7dab73b937924d7d7a6d0e7fdcc273c4ca454650ceefe38a562a4a4c9ab85887bdde477cff83a73bd5bc1b748407ee22b81e7d17a6fa73477bd85decf717f498030a093f05f6fc3d82b81963bd6e5bacf9c198dacc733f9b5e38bde52219ba5af15074fd4b03679d84cad7e764d7dc433311f10734c9775b75ee07195003a46d49f649d299d83640d2cad89c1836466810f3a82c861fb93427898762f5c975ab86ca0fa : ℤ) + 5 = 0x95303ec3d47e42d2021b1de6506a38e42a37167bda1f99c007f9fc91e1c88a8f61a29049c671db855606a55fb9fbb91891834cf60d12d996c2573fd0abdca759ea175cdfd5823ffec50344ce8f3e301c448bfe44206bc8fc81e2da85a70a53f4787161c7498098dea60fe157c56d5f1805b854dcb9b645f10883a1c26d36739d40f9ad83a8e936057634d4104a3061cc6ae7b7555ec5b2cad75f5b193c84aa5bb8de604b4e4ac0fbcdbc1561ae482a5ec1db798fad2b50c6c33913fa507313e626871b93f6379a6f8d1968c4fd0cd4756c769bcd2f9d9e5edcb4de68dff9d9775252235b296000cac9e54ae3a7b5a7ea7e80858a5c6b87882270c503ad8f7eb6cacf7217d414a0913cda6015c2f7dab73b937924d7d7a6d0e7fdcc273c4ca454650ceefe38a562a4a4c9ab85887bdde477cff83a73bd5bc1b748407ee22b81e7d17a6fa73477bd85decf717f498030a093f05f6fc3d82b81963bd6e5bacf9c198dacc733f9b5e38bde52219ba5af15074fd4b03679d84cad7e764d7dc433311f10734c9775b75ee07195003a46d49f649d299d83640d2cad89c1836466810f3a82c861fb93427898762f5c975ab86ca0ff by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0085 :
    betaHardy (catalogLo (84 : Fin 1000)) * betaHardy (catalogHi (84 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
