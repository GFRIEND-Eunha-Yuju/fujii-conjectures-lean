import Fujii.HardyHigh.Row0016Part00
import Fujii.HardyHigh.Row0016Part01
import Fujii.HardyHigh.Row0016Part02
import Fujii.HardyHigh.Row0016Part03
import Fujii.HardyHigh.Row0016Part04
import Fujii.HardyHigh.Row0016Part05
import Fujii.HardyHigh.Row0016Part06
import Fujii.HardyHigh.Row0016Part07
import Fujii.HardyHigh.Row0016Part08
import Fujii.HardyHigh.Row0016Part09
import Fujii.HardyHigh.Row0016Part10
import Fujii.HardyHigh.Row0016Part11
import Fujii.HardyHigh.Row0016Part12
import Fujii.HardyHigh.Row0016Part13
import Fujii.HardyHigh.Row0016Part14
import Fujii.HardyHigh.Row0016Part15
import Fujii.HardyHigh.Row0016Part16
import Fujii.HardyHigh.Row0016Part17
import Fujii.HardyHigh.Row0016Part18
import Fujii.HardyHigh.Row0016Part19
import Fujii.HardyHigh.Row0016Part20
import Fujii.HardyHigh.Row0016Part21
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
  ⟨highNodesPart00, Row0016Part00.lo⟩,
  ⟨highNodesPart01, Row0016Part01.lo⟩,
  ⟨highNodesPart02, Row0016Part02.lo⟩,
  ⟨highNodesPart03, Row0016Part03.lo⟩,
  ⟨highNodesPart04, Row0016Part04.lo⟩,
  ⟨highNodesPart05, Row0016Part05.lo⟩,
  ⟨highNodesPart06, Row0016Part06.lo⟩,
  ⟨highNodesPart07, Row0016Part07.lo⟩,
  ⟨highNodesPart08, Row0016Part08.lo⟩,
  ⟨highNodesPart09, Row0016Part09.lo⟩,
  ⟨highNodesPart10, Row0016Part10.lo⟩,
  ⟨highNodesPart11, Row0016Part11.lo⟩,
  ⟨highNodesPart12, Row0016Part12.lo⟩,
  ⟨highNodesPart13, Row0016Part13.lo⟩,
  ⟨highNodesPart14, Row0016Part14.lo⟩,
  ⟨highNodesPart15, Row0016Part15.lo⟩,
  ⟨highNodesPart16, Row0016Part16.lo⟩,
  ⟨highNodesPart17, Row0016Part17.lo⟩,
  ⟨highNodesPart18, Row0016Part18.lo⟩,
  ⟨highNodesPart19, Row0016Part19.lo⟩,
  ⟨highNodesPart20, Row0016Part20.lo⟩,
  ⟨highNodesPart21, Row0016Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x29ce9d19000630d4da4ae31b13e5ff1e7be663ae8e6f9ecceb673d22d372fad5716c2b23b5645ad5a4803188573b442bab564c72f61ba1874bbb2c152069d9e52761218a4fadd14ad1f42aa539508c09ca96014ea55da339bc683746cd35916006d2f50a2fb28e12b4c59f36dbc5a499c14c4fd9dfd0b072d0ca9eda32b18b99a66a6ee28025c5a2ff7a067bd8efddfcda7c27ae8fb186245af83dd67554830abf705401f2bdd9cf1ccbb9a9b9cbb1e11afd144ac99cb0172a840f649c213230fb4bcf2d987b65a9620e37edb95d781c317ab5271079566b3236cd2ca740389b705faef0be7dde992bc51ba01435606970a902beb10e982a1e792404550fbd61a75e229cc96da954ac1ddaec207e9e119947e6eecdd695dff7d8920300adf279b2d120457a0b4e341c3b70061bd1a45c8d4e3bdfede5fde991581e6d87c9a812c53f6ff2966e69ca1feeed80201cf7f71b6217e6bf71948cce01375ac04b7e4e6a4120e24c1cb7b08fe4abdcaebed607441e7daad003b48ae7f03a98a081bce407a1b87ff34b2ace9bb76534fc14540d4aac0763a2980b476cef35b09e6c9e9aed589109245546311fe84c0ad222b735d8 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0016Part00.lo_sum,
    Row0016Part01.lo_sum,
    Row0016Part02.lo_sum,
    Row0016Part03.lo_sum,
    Row0016Part04.lo_sum,
    Row0016Part05.lo_sum,
    Row0016Part06.lo_sum,
    Row0016Part07.lo_sum,
    Row0016Part08.lo_sum,
    Row0016Part09.lo_sum,
    Row0016Part10.lo_sum,
    Row0016Part11.lo_sum,
    Row0016Part12.lo_sum,
    Row0016Part13.lo_sum,
    Row0016Part14.lo_sum,
    Row0016Part15.lo_sum,
    Row0016Part16.lo_sum,
    Row0016Part17.lo_sum,
    Row0016Part18.lo_sum,
    Row0016Part19.lo_sum,
    Row0016Part20.lo_sum,
    Row0016Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0016Part00.hi⟩,
  ⟨highNodesPart01, Row0016Part01.hi⟩,
  ⟨highNodesPart02, Row0016Part02.hi⟩,
  ⟨highNodesPart03, Row0016Part03.hi⟩,
  ⟨highNodesPart04, Row0016Part04.hi⟩,
  ⟨highNodesPart05, Row0016Part05.hi⟩,
  ⟨highNodesPart06, Row0016Part06.hi⟩,
  ⟨highNodesPart07, Row0016Part07.hi⟩,
  ⟨highNodesPart08, Row0016Part08.hi⟩,
  ⟨highNodesPart09, Row0016Part09.hi⟩,
  ⟨highNodesPart10, Row0016Part10.hi⟩,
  ⟨highNodesPart11, Row0016Part11.hi⟩,
  ⟨highNodesPart12, Row0016Part12.hi⟩,
  ⟨highNodesPart13, Row0016Part13.hi⟩,
  ⟨highNodesPart14, Row0016Part14.hi⟩,
  ⟨highNodesPart15, Row0016Part15.hi⟩,
  ⟨highNodesPart16, Row0016Part16.hi⟩,
  ⟨highNodesPart17, Row0016Part17.hi⟩,
  ⟨highNodesPart18, Row0016Part18.hi⟩,
  ⟨highNodesPart19, Row0016Part19.hi⟩,
  ⟨highNodesPart20, Row0016Part20.hi⟩,
  ⟨highNodesPart21, Row0016Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x29ce9d19000630d4da4ae31b13e5ff1e7be663ae8e6f9ecceb673d22d372fad5716c2b23b5645ad5a4803188573b442bab564c72f61ba1874bbb2c152069d9e52761218a4fadd14ad1f42aa539508c09ca96014ea55da339bc683746cd35916006d2f50a2fb28e12b4c59f36dbc5a499c14c4fd9dfd0b072d0ca9eda32b18b99a66a6ee28025c5a2ff7a067bd8efddfcda7c27ae8fb186245af83dd67554830abf705401f2bdd9cf1ccbb9a9b9cbb1e11afd144ac99cb0172a840f649c213230fb4bcf2d987b65a9620e37edb95d781c317ab5271079566b3236cd2ca740389b705faef0be7dde992bc51ba01435606970a902beb10e982a1e792404550fbd61a75e229cc96da954ac1ddaec207e9e119947e6eecdd695dff7d8920300adf279b2d120457a0b4e341c3b70061bd1a45c8d4e3bdfede5fde991581e6d87c9a812c53f6ff2966e69ca1feeed80201cf7f71b6217e6bf71948cce01375ac04b7e4e6a4120e24c1cb7b08fe4abdcaebed607441e7daad003b48ae7f03a98a081bce407a1b87ff34b2ace9bb76534fc14540d4aac0763a2980b476cef35b09e6c9e9aed589109245546311fe84c0ad222b735dd (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0016Part00.hi_sum,
    Row0016Part01.hi_sum,
    Row0016Part02.hi_sum,
    Row0016Part03.hi_sum,
    Row0016Part04.hi_sum,
    Row0016Part05.hi_sum,
    Row0016Part06.hi_sum,
    Row0016Part07.hi_sum,
    Row0016Part08.hi_sum,
    Row0016Part09.hi_sum,
    Row0016Part10.hi_sum,
    Row0016Part11.hi_sum,
    Row0016Part12.hi_sum,
    Row0016Part13.hi_sum,
    Row0016Part14.hi_sum,
    Row0016Part15.hi_sum,
    Row0016Part16.hi_sum,
    Row0016Part17.hi_sum,
    Row0016Part18.hi_sum,
    Row0016Part19.hi_sum,
    Row0016Part20.hi_sum,
    Row0016Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (15 : Fin 1000) = true := by
  have hlo : (rowAt (15 : Fin 1000).val).lo = 0x29ce9d19000630d4da4ae31b13e5ff1e7be663ae8e6f9ecceb673d22d372fad5716c2b23b5645ad5a4803188573b442bab564c72f61ba1874bbb2c152069d9e52761218a4fadd14ad1f42aa539508c09ca96014ea55da339bc683746cd35916006d2f50a2fb28e12b4c59f36dbc5a499c14c4fd9dfd0b072d0ca9eda32b18b99a66a6ee28025c5a2ff7a067bd8efddfcda7c27ae8fb186245af83dd67554830abf705401f2bdd9cf1ccbb9a9b9cbb1e11afd144ac99cb0172a840f649c213230fb4bcf2d987b65a9620e37edb95d781c317ab5271079566b3236cd2ca740389b705faef0be7dde992bc51ba01435606970a902beb10e982a1e792404550fbd61a75e229cc96da954ac1ddaec207e9e119947e6eecdd695dff7d8920300adf279b2d120457a0b4e341c3b70061bd1a45c8d4e3bdfede5fde991581e6d87c9a812c53f6ff2966e69ca1feeed80201cf7f71b6217e6bf71948cce01375ac04b7e4e6a4120e24c1cb7b08fe4abdcaebed607441e7daad003b48ae7f03a98a081bce407a1b87ff34b2ace9bb76534fc14540d4aac0763a2980b476cef35b09e6c9e9aed589109245546311fe84c0ad222b735d8 := by decide +kernel
  have hden : bracketDen (focusAt (15 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x29ce9d19000630d4da4ae31b13e5ff1e7be663ae8e6f9ecceb673d22d372fad5716c2b23b5645ad5a4803188573b442bab564c72f61ba1874bbb2c152069d9e52761218a4fadd14ad1f42aa539508c09ca96014ea55da339bc683746cd35916006d2f50a2fb28e12b4c59f36dbc5a499c14c4fd9dfd0b072d0ca9eda32b18b99a66a6ee28025c5a2ff7a067bd8efddfcda7c27ae8fb186245af83dd67554830abf705401f2bdd9cf1ccbb9a9b9cbb1e11afd144ac99cb0172a840f649c213230fb4bcf2d987b65a9620e37edb95d781c317ab5271079566b3236cd2ca740389b705faef0be7dde992bc51ba01435606970a902beb10e982a1e792404550fbd61a75e229cc96da954ac1ddaec207e9e119947e6eecdd695dff7d8920300adf279b2d120457a0b4e341c3b70061bd1a45c8d4e3bdfede5fde991581e6d87c9a812c53f6ff2966e69ca1feeed80201cf7f71b6217e6bf71948cce01375ac04b7e4e6a4120e24c1cb7b08fe4abdcaebed607441e7daad003b48ae7f03a98a081bce407a1b87ff34b2ace9bb76534fc14540d4aac0763a2980b476cef35b09e6c9e9aed589109245546311fe84c0ad222b735d8 : ℤ) + 5 = 0x29ce9d19000630d4da4ae31b13e5ff1e7be663ae8e6f9ecceb673d22d372fad5716c2b23b5645ad5a4803188573b442bab564c72f61ba1874bbb2c152069d9e52761218a4fadd14ad1f42aa539508c09ca96014ea55da339bc683746cd35916006d2f50a2fb28e12b4c59f36dbc5a499c14c4fd9dfd0b072d0ca9eda32b18b99a66a6ee28025c5a2ff7a067bd8efddfcda7c27ae8fb186245af83dd67554830abf705401f2bdd9cf1ccbb9a9b9cbb1e11afd144ac99cb0172a840f649c213230fb4bcf2d987b65a9620e37edb95d781c317ab5271079566b3236cd2ca740389b705faef0be7dde992bc51ba01435606970a902beb10e982a1e792404550fbd61a75e229cc96da954ac1ddaec207e9e119947e6eecdd695dff7d8920300adf279b2d120457a0b4e341c3b70061bd1a45c8d4e3bdfede5fde991581e6d87c9a812c53f6ff2966e69ca1feeed80201cf7f71b6217e6bf71948cce01375ac04b7e4e6a4120e24c1cb7b08fe4abdcaebed607441e7daad003b48ae7f03a98a081bce407a1b87ff34b2ace9bb76534fc14540d4aac0763a2980b476cef35b09e6c9e9aed589109245546311fe84c0ad222b735dd by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0016 :
    betaHardy (catalogLo (15 : Fin 1000)) * betaHardy (catalogHi (15 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
