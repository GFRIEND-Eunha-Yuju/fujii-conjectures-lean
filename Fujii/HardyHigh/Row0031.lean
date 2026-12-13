import Fujii.HardyHigh.Row0031Part00
import Fujii.HardyHigh.Row0031Part01
import Fujii.HardyHigh.Row0031Part02
import Fujii.HardyHigh.Row0031Part03
import Fujii.HardyHigh.Row0031Part04
import Fujii.HardyHigh.Row0031Part05
import Fujii.HardyHigh.Row0031Part06
import Fujii.HardyHigh.Row0031Part07
import Fujii.HardyHigh.Row0031Part08
import Fujii.HardyHigh.Row0031Part09
import Fujii.HardyHigh.Row0031Part10
import Fujii.HardyHigh.Row0031Part11
import Fujii.HardyHigh.Row0031Part12
import Fujii.HardyHigh.Row0031Part13
import Fujii.HardyHigh.Row0031Part14
import Fujii.HardyHigh.Row0031Part15
import Fujii.HardyHigh.Row0031Part16
import Fujii.HardyHigh.Row0031Part17
import Fujii.HardyHigh.Row0031Part18
import Fujii.HardyHigh.Row0031Part19
import Fujii.HardyHigh.Row0031Part20
import Fujii.HardyHigh.Row0031Part21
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
  ⟨highNodesPart00, Row0031Part00.lo⟩,
  ⟨highNodesPart01, Row0031Part01.lo⟩,
  ⟨highNodesPart02, Row0031Part02.lo⟩,
  ⟨highNodesPart03, Row0031Part03.lo⟩,
  ⟨highNodesPart04, Row0031Part04.lo⟩,
  ⟨highNodesPart05, Row0031Part05.lo⟩,
  ⟨highNodesPart06, Row0031Part06.lo⟩,
  ⟨highNodesPart07, Row0031Part07.lo⟩,
  ⟨highNodesPart08, Row0031Part08.lo⟩,
  ⟨highNodesPart09, Row0031Part09.lo⟩,
  ⟨highNodesPart10, Row0031Part10.lo⟩,
  ⟨highNodesPart11, Row0031Part11.lo⟩,
  ⟨highNodesPart12, Row0031Part12.lo⟩,
  ⟨highNodesPart13, Row0031Part13.lo⟩,
  ⟨highNodesPart14, Row0031Part14.lo⟩,
  ⟨highNodesPart15, Row0031Part15.lo⟩,
  ⟨highNodesPart16, Row0031Part16.lo⟩,
  ⟨highNodesPart17, Row0031Part17.lo⟩,
  ⟨highNodesPart18, Row0031Part18.lo⟩,
  ⟨highNodesPart19, Row0031Part19.lo⟩,
  ⟨highNodesPart20, Row0031Part20.lo⟩,
  ⟨highNodesPart21, Row0031Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x445daa9b5a150021027a88359f6b5f95040e586553bb41fe77914e25dd91a784c28d955f7d81b654f4e28809a0e625a127049655b89ab12d04f95212a000032ca6e25174a67bbdd9e16d67dd365925efaba71a23001b8687acd24e4baffff7cf671a736c0d63909f73fa5c813d7bb2508102d5ff4c9481aac988b932dbbaddc2559f2f6c56da76a7cc6fa2c19ffa03ffbe0e7bdce826f2c50c5b776e50fef05800d848b6576cca5c729dd2757bf111771bbb56ed0bb059f9e07642407daf08d85543afd4c259802f2cfe732a3aa2c314f3daa2f49527fad9c0bb2bd4d6b4853d0ba6221c5b9a7929aa72b8e0b26d8d9204699d16fec0f4d1851a4e0bcfec34dd045fd07ccc7d8b38ea7b1976e600ca06713067f104d87bb819502660a4d48a88ed0a9207d5da745845e6d9bd0e4948fa817f450688f3f33a9fbf880d558828fb59120b796f9916099a72b86382cfd3fd4ff5ef043e186ab412b82bd6f6a1c93d6a5a29910f5e52bc2bfb5d8cb47deef9c301097faea73569d21b0a062efe082216d2d5549e5ec540c5a41be3cddea637140ae1e05b38a9bfe8ea49df4b9477c4faa055f567438814837d8d8351e0971142 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0031Part00.lo_sum,
    Row0031Part01.lo_sum,
    Row0031Part02.lo_sum,
    Row0031Part03.lo_sum,
    Row0031Part04.lo_sum,
    Row0031Part05.lo_sum,
    Row0031Part06.lo_sum,
    Row0031Part07.lo_sum,
    Row0031Part08.lo_sum,
    Row0031Part09.lo_sum,
    Row0031Part10.lo_sum,
    Row0031Part11.lo_sum,
    Row0031Part12.lo_sum,
    Row0031Part13.lo_sum,
    Row0031Part14.lo_sum,
    Row0031Part15.lo_sum,
    Row0031Part16.lo_sum,
    Row0031Part17.lo_sum,
    Row0031Part18.lo_sum,
    Row0031Part19.lo_sum,
    Row0031Part20.lo_sum,
    Row0031Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0031Part00.hi⟩,
  ⟨highNodesPart01, Row0031Part01.hi⟩,
  ⟨highNodesPart02, Row0031Part02.hi⟩,
  ⟨highNodesPart03, Row0031Part03.hi⟩,
  ⟨highNodesPart04, Row0031Part04.hi⟩,
  ⟨highNodesPart05, Row0031Part05.hi⟩,
  ⟨highNodesPart06, Row0031Part06.hi⟩,
  ⟨highNodesPart07, Row0031Part07.hi⟩,
  ⟨highNodesPart08, Row0031Part08.hi⟩,
  ⟨highNodesPart09, Row0031Part09.hi⟩,
  ⟨highNodesPart10, Row0031Part10.hi⟩,
  ⟨highNodesPart11, Row0031Part11.hi⟩,
  ⟨highNodesPart12, Row0031Part12.hi⟩,
  ⟨highNodesPart13, Row0031Part13.hi⟩,
  ⟨highNodesPart14, Row0031Part14.hi⟩,
  ⟨highNodesPart15, Row0031Part15.hi⟩,
  ⟨highNodesPart16, Row0031Part16.hi⟩,
  ⟨highNodesPart17, Row0031Part17.hi⟩,
  ⟨highNodesPart18, Row0031Part18.hi⟩,
  ⟨highNodesPart19, Row0031Part19.hi⟩,
  ⟨highNodesPart20, Row0031Part20.hi⟩,
  ⟨highNodesPart21, Row0031Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x445daa9b5a150021027a88359f6b5f95040e586553bb41fe77914e25dd91a784c28d955f7d81b654f4e28809a0e625a127049655b89ab12d04f95212a000032ca6e25174a67bbdd9e16d67dd365925efaba71a23001b8687acd24e4baffff7cf671a736c0d63909f73fa5c813d7bb2508102d5ff4c9481aac988b932dbbaddc2559f2f6c56da76a7cc6fa2c19ffa03ffbe0e7bdce826f2c50c5b776e50fef05800d848b6576cca5c729dd2757bf111771bbb56ed0bb059f9e07642407daf08d85543afd4c259802f2cfe732a3aa2c314f3daa2f49527fad9c0bb2bd4d6b4853d0ba6221c5b9a7929aa72b8e0b26d8d9204699d16fec0f4d1851a4e0bcfec34dd045fd07ccc7d8b38ea7b1976e600ca06713067f104d87bb819502660a4d48a88ed0a9207d5da745845e6d9bd0e4948fa817f450688f3f33a9fbf880d558828fb59120b796f9916099a72b86382cfd3fd4ff5ef043e186ab412b82bd6f6a1c93d6a5a29910f5e52bc2bfb5d8cb47deef9c301097faea73569d21b0a062efe082216d2d5549e5ec540c5a41be3cddea637140ae1e05b38a9bfe8ea49df4b9477c4faa055f567438814837d8d8351e0971147 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0031Part00.hi_sum,
    Row0031Part01.hi_sum,
    Row0031Part02.hi_sum,
    Row0031Part03.hi_sum,
    Row0031Part04.hi_sum,
    Row0031Part05.hi_sum,
    Row0031Part06.hi_sum,
    Row0031Part07.hi_sum,
    Row0031Part08.hi_sum,
    Row0031Part09.hi_sum,
    Row0031Part10.hi_sum,
    Row0031Part11.hi_sum,
    Row0031Part12.hi_sum,
    Row0031Part13.hi_sum,
    Row0031Part14.hi_sum,
    Row0031Part15.hi_sum,
    Row0031Part16.hi_sum,
    Row0031Part17.hi_sum,
    Row0031Part18.hi_sum,
    Row0031Part19.hi_sum,
    Row0031Part20.hi_sum,
    Row0031Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (30 : Fin 1000) = true := by
  have hlo : (rowAt (30 : Fin 1000).val).lo = 0x445daa9b5a150021027a88359f6b5f95040e586553bb41fe77914e25dd91a784c28d955f7d81b654f4e28809a0e625a127049655b89ab12d04f95212a000032ca6e25174a67bbdd9e16d67dd365925efaba71a23001b8687acd24e4baffff7cf671a736c0d63909f73fa5c813d7bb2508102d5ff4c9481aac988b932dbbaddc2559f2f6c56da76a7cc6fa2c19ffa03ffbe0e7bdce826f2c50c5b776e50fef05800d848b6576cca5c729dd2757bf111771bbb56ed0bb059f9e07642407daf08d85543afd4c259802f2cfe732a3aa2c314f3daa2f49527fad9c0bb2bd4d6b4853d0ba6221c5b9a7929aa72b8e0b26d8d9204699d16fec0f4d1851a4e0bcfec34dd045fd07ccc7d8b38ea7b1976e600ca06713067f104d87bb819502660a4d48a88ed0a9207d5da745845e6d9bd0e4948fa817f450688f3f33a9fbf880d558828fb59120b796f9916099a72b86382cfd3fd4ff5ef043e186ab412b82bd6f6a1c93d6a5a29910f5e52bc2bfb5d8cb47deef9c301097faea73569d21b0a062efe082216d2d5549e5ec540c5a41be3cddea637140ae1e05b38a9bfe8ea49df4b9477c4faa055f567438814837d8d8351e0971142 := by decide +kernel
  have hden : bracketDen (focusAt (30 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x445daa9b5a150021027a88359f6b5f95040e586553bb41fe77914e25dd91a784c28d955f7d81b654f4e28809a0e625a127049655b89ab12d04f95212a000032ca6e25174a67bbdd9e16d67dd365925efaba71a23001b8687acd24e4baffff7cf671a736c0d63909f73fa5c813d7bb2508102d5ff4c9481aac988b932dbbaddc2559f2f6c56da76a7cc6fa2c19ffa03ffbe0e7bdce826f2c50c5b776e50fef05800d848b6576cca5c729dd2757bf111771bbb56ed0bb059f9e07642407daf08d85543afd4c259802f2cfe732a3aa2c314f3daa2f49527fad9c0bb2bd4d6b4853d0ba6221c5b9a7929aa72b8e0b26d8d9204699d16fec0f4d1851a4e0bcfec34dd045fd07ccc7d8b38ea7b1976e600ca06713067f104d87bb819502660a4d48a88ed0a9207d5da745845e6d9bd0e4948fa817f450688f3f33a9fbf880d558828fb59120b796f9916099a72b86382cfd3fd4ff5ef043e186ab412b82bd6f6a1c93d6a5a29910f5e52bc2bfb5d8cb47deef9c301097faea73569d21b0a062efe082216d2d5549e5ec540c5a41be3cddea637140ae1e05b38a9bfe8ea49df4b9477c4faa055f567438814837d8d8351e0971142 : ℤ) + 5 = 0x445daa9b5a150021027a88359f6b5f95040e586553bb41fe77914e25dd91a784c28d955f7d81b654f4e28809a0e625a127049655b89ab12d04f95212a000032ca6e25174a67bbdd9e16d67dd365925efaba71a23001b8687acd24e4baffff7cf671a736c0d63909f73fa5c813d7bb2508102d5ff4c9481aac988b932dbbaddc2559f2f6c56da76a7cc6fa2c19ffa03ffbe0e7bdce826f2c50c5b776e50fef05800d848b6576cca5c729dd2757bf111771bbb56ed0bb059f9e07642407daf08d85543afd4c259802f2cfe732a3aa2c314f3daa2f49527fad9c0bb2bd4d6b4853d0ba6221c5b9a7929aa72b8e0b26d8d9204699d16fec0f4d1851a4e0bcfec34dd045fd07ccc7d8b38ea7b1976e600ca06713067f104d87bb819502660a4d48a88ed0a9207d5da745845e6d9bd0e4948fa817f450688f3f33a9fbf880d558828fb59120b796f9916099a72b86382cfd3fd4ff5ef043e186ab412b82bd6f6a1c93d6a5a29910f5e52bc2bfb5d8cb47deef9c301097faea73569d21b0a062efe082216d2d5549e5ec540c5a41be3cddea637140ae1e05b38a9bfe8ea49df4b9477c4faa055f567438814837d8d8351e0971147 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0031 :
    betaHardy (catalogLo (30 : Fin 1000)) * betaHardy (catalogHi (30 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
