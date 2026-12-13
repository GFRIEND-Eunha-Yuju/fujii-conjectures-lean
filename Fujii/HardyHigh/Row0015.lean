import Fujii.HardyHigh.Row0015Part00
import Fujii.HardyHigh.Row0015Part01
import Fujii.HardyHigh.Row0015Part02
import Fujii.HardyHigh.Row0015Part03
import Fujii.HardyHigh.Row0015Part04
import Fujii.HardyHigh.Row0015Part05
import Fujii.HardyHigh.Row0015Part06
import Fujii.HardyHigh.Row0015Part07
import Fujii.HardyHigh.Row0015Part08
import Fujii.HardyHigh.Row0015Part09
import Fujii.HardyHigh.Row0015Part10
import Fujii.HardyHigh.Row0015Part11
import Fujii.HardyHigh.Row0015Part12
import Fujii.HardyHigh.Row0015Part13
import Fujii.HardyHigh.Row0015Part14
import Fujii.HardyHigh.Row0015Part15
import Fujii.HardyHigh.Row0015Part16
import Fujii.HardyHigh.Row0015Part17
import Fujii.HardyHigh.Row0015Part18
import Fujii.HardyHigh.Row0015Part19
import Fujii.HardyHigh.Row0015Part20
import Fujii.HardyHigh.Row0015Part21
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
  ⟨highNodesPart00, Row0015Part00.lo⟩,
  ⟨highNodesPart01, Row0015Part01.lo⟩,
  ⟨highNodesPart02, Row0015Part02.lo⟩,
  ⟨highNodesPart03, Row0015Part03.lo⟩,
  ⟨highNodesPart04, Row0015Part04.lo⟩,
  ⟨highNodesPart05, Row0015Part05.lo⟩,
  ⟨highNodesPart06, Row0015Part06.lo⟩,
  ⟨highNodesPart07, Row0015Part07.lo⟩,
  ⟨highNodesPart08, Row0015Part08.lo⟩,
  ⟨highNodesPart09, Row0015Part09.lo⟩,
  ⟨highNodesPart10, Row0015Part10.lo⟩,
  ⟨highNodesPart11, Row0015Part11.lo⟩,
  ⟨highNodesPart12, Row0015Part12.lo⟩,
  ⟨highNodesPart13, Row0015Part13.lo⟩,
  ⟨highNodesPart14, Row0015Part14.lo⟩,
  ⟨highNodesPart15, Row0015Part15.lo⟩,
  ⟨highNodesPart16, Row0015Part16.lo⟩,
  ⟨highNodesPart17, Row0015Part17.lo⟩,
  ⟨highNodesPart18, Row0015Part18.lo⟩,
  ⟨highNodesPart19, Row0015Part19.lo⟩,
  ⟨highNodesPart20, Row0015Part20.lo⟩,
  ⟨highNodesPart21, Row0015Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x28529ac483b40595895fc96be1a65b3f55755e225e3921bf09aff61158cfd0b52f6c43e8bf3082c674a156d513e4238f0309579a86f4740655799eb1914c948b8fffaa76a7e383d7e12d7c916c816f35bbdabee21eb717fe2864e6e726cd86fcfd7004072c3154fe78147f5c29f5c7c257accd8348cb022f069da810b15d704d77e18a0f1e52b780405093bdd985eca94c6075c5be17b4e17b2d3d12b985613df0ef0efa1f97bc1954f67f4fbc76a0050a0bf967400132d68d749a61d0c044046ce5525043db437738ec88b4ecef8f4cf7025ef4191b8b568ae17848f408cf1cc22b03f14c4c0b397e13d88e8b9cd3da988ec98db560fab13a115fc2caa0fdd34b4509dbfb281346f7c2d7b7a65ce26d7dbfe3ffc2f3aa7a838717a340a0428b43788d1a40d2a1156d0f568449c2a908855fcda7eff7341d80e3d5d18a7601623d71ad07b613d1a29206aa0013021730d1432943dd497b287451af599930ab614ae0ead18540bfc71e636a405854e579c195c0712b5698be29b495c0565b209114dac15e6c05c2b4d2030a4ad474671a7f2b14f13cc8b1d56f4e3b49d17de3b44c22c053d9f934f2fcb597c49437beede9 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0015Part00.lo_sum,
    Row0015Part01.lo_sum,
    Row0015Part02.lo_sum,
    Row0015Part03.lo_sum,
    Row0015Part04.lo_sum,
    Row0015Part05.lo_sum,
    Row0015Part06.lo_sum,
    Row0015Part07.lo_sum,
    Row0015Part08.lo_sum,
    Row0015Part09.lo_sum,
    Row0015Part10.lo_sum,
    Row0015Part11.lo_sum,
    Row0015Part12.lo_sum,
    Row0015Part13.lo_sum,
    Row0015Part14.lo_sum,
    Row0015Part15.lo_sum,
    Row0015Part16.lo_sum,
    Row0015Part17.lo_sum,
    Row0015Part18.lo_sum,
    Row0015Part19.lo_sum,
    Row0015Part20.lo_sum,
    Row0015Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0015Part00.hi⟩,
  ⟨highNodesPart01, Row0015Part01.hi⟩,
  ⟨highNodesPart02, Row0015Part02.hi⟩,
  ⟨highNodesPart03, Row0015Part03.hi⟩,
  ⟨highNodesPart04, Row0015Part04.hi⟩,
  ⟨highNodesPart05, Row0015Part05.hi⟩,
  ⟨highNodesPart06, Row0015Part06.hi⟩,
  ⟨highNodesPart07, Row0015Part07.hi⟩,
  ⟨highNodesPart08, Row0015Part08.hi⟩,
  ⟨highNodesPart09, Row0015Part09.hi⟩,
  ⟨highNodesPart10, Row0015Part10.hi⟩,
  ⟨highNodesPart11, Row0015Part11.hi⟩,
  ⟨highNodesPart12, Row0015Part12.hi⟩,
  ⟨highNodesPart13, Row0015Part13.hi⟩,
  ⟨highNodesPart14, Row0015Part14.hi⟩,
  ⟨highNodesPart15, Row0015Part15.hi⟩,
  ⟨highNodesPart16, Row0015Part16.hi⟩,
  ⟨highNodesPart17, Row0015Part17.hi⟩,
  ⟨highNodesPart18, Row0015Part18.hi⟩,
  ⟨highNodesPart19, Row0015Part19.hi⟩,
  ⟨highNodesPart20, Row0015Part20.hi⟩,
  ⟨highNodesPart21, Row0015Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x28529ac483b40595895fc96be1a65b3f55755e225e3921bf09aff61158cfd0b52f6c43e8bf3082c674a156d513e4238f0309579a86f4740655799eb1914c948b8fffaa76a7e383d7e12d7c916c816f35bbdabee21eb717fe2864e6e726cd86fcfd7004072c3154fe78147f5c29f5c7c257accd8348cb022f069da810b15d704d77e18a0f1e52b780405093bdd985eca94c6075c5be17b4e17b2d3d12b985613df0ef0efa1f97bc1954f67f4fbc76a0050a0bf967400132d68d749a61d0c044046ce5525043db437738ec88b4ecef8f4cf7025ef4191b8b568ae17848f408cf1cc22b03f14c4c0b397e13d88e8b9cd3da988ec98db560fab13a115fc2caa0fdd34b4509dbfb281346f7c2d7b7a65ce26d7dbfe3ffc2f3aa7a838717a340a0428b43788d1a40d2a1156d0f568449c2a908855fcda7eff7341d80e3d5d18a7601623d71ad07b613d1a29206aa0013021730d1432943dd497b287451af599930ab614ae0ead18540bfc71e636a405854e579c195c0712b5698be29b495c0565b209114dac15e6c05c2b4d2030a4ad474671a7f2b14f13cc8b1d56f4e3b49d17de3b44c22c053d9f934f2fcb597c49437beedee (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0015Part00.hi_sum,
    Row0015Part01.hi_sum,
    Row0015Part02.hi_sum,
    Row0015Part03.hi_sum,
    Row0015Part04.hi_sum,
    Row0015Part05.hi_sum,
    Row0015Part06.hi_sum,
    Row0015Part07.hi_sum,
    Row0015Part08.hi_sum,
    Row0015Part09.hi_sum,
    Row0015Part10.hi_sum,
    Row0015Part11.hi_sum,
    Row0015Part12.hi_sum,
    Row0015Part13.hi_sum,
    Row0015Part14.hi_sum,
    Row0015Part15.hi_sum,
    Row0015Part16.hi_sum,
    Row0015Part17.hi_sum,
    Row0015Part18.hi_sum,
    Row0015Part19.hi_sum,
    Row0015Part20.hi_sum,
    Row0015Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (14 : Fin 1000) = true := by
  have hlo : (rowAt (14 : Fin 1000).val).lo = 0x28529ac483b40595895fc96be1a65b3f55755e225e3921bf09aff61158cfd0b52f6c43e8bf3082c674a156d513e4238f0309579a86f4740655799eb1914c948b8fffaa76a7e383d7e12d7c916c816f35bbdabee21eb717fe2864e6e726cd86fcfd7004072c3154fe78147f5c29f5c7c257accd8348cb022f069da810b15d704d77e18a0f1e52b780405093bdd985eca94c6075c5be17b4e17b2d3d12b985613df0ef0efa1f97bc1954f67f4fbc76a0050a0bf967400132d68d749a61d0c044046ce5525043db437738ec88b4ecef8f4cf7025ef4191b8b568ae17848f408cf1cc22b03f14c4c0b397e13d88e8b9cd3da988ec98db560fab13a115fc2caa0fdd34b4509dbfb281346f7c2d7b7a65ce26d7dbfe3ffc2f3aa7a838717a340a0428b43788d1a40d2a1156d0f568449c2a908855fcda7eff7341d80e3d5d18a7601623d71ad07b613d1a29206aa0013021730d1432943dd497b287451af599930ab614ae0ead18540bfc71e636a405854e579c195c0712b5698be29b495c0565b209114dac15e6c05c2b4d2030a4ad474671a7f2b14f13cc8b1d56f4e3b49d17de3b44c22c053d9f934f2fcb597c49437beede9 := by decide +kernel
  have hden : bracketDen (focusAt (14 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x28529ac483b40595895fc96be1a65b3f55755e225e3921bf09aff61158cfd0b52f6c43e8bf3082c674a156d513e4238f0309579a86f4740655799eb1914c948b8fffaa76a7e383d7e12d7c916c816f35bbdabee21eb717fe2864e6e726cd86fcfd7004072c3154fe78147f5c29f5c7c257accd8348cb022f069da810b15d704d77e18a0f1e52b780405093bdd985eca94c6075c5be17b4e17b2d3d12b985613df0ef0efa1f97bc1954f67f4fbc76a0050a0bf967400132d68d749a61d0c044046ce5525043db437738ec88b4ecef8f4cf7025ef4191b8b568ae17848f408cf1cc22b03f14c4c0b397e13d88e8b9cd3da988ec98db560fab13a115fc2caa0fdd34b4509dbfb281346f7c2d7b7a65ce26d7dbfe3ffc2f3aa7a838717a340a0428b43788d1a40d2a1156d0f568449c2a908855fcda7eff7341d80e3d5d18a7601623d71ad07b613d1a29206aa0013021730d1432943dd497b287451af599930ab614ae0ead18540bfc71e636a405854e579c195c0712b5698be29b495c0565b209114dac15e6c05c2b4d2030a4ad474671a7f2b14f13cc8b1d56f4e3b49d17de3b44c22c053d9f934f2fcb597c49437beede9 : ℤ) + 5 = 0x28529ac483b40595895fc96be1a65b3f55755e225e3921bf09aff61158cfd0b52f6c43e8bf3082c674a156d513e4238f0309579a86f4740655799eb1914c948b8fffaa76a7e383d7e12d7c916c816f35bbdabee21eb717fe2864e6e726cd86fcfd7004072c3154fe78147f5c29f5c7c257accd8348cb022f069da810b15d704d77e18a0f1e52b780405093bdd985eca94c6075c5be17b4e17b2d3d12b985613df0ef0efa1f97bc1954f67f4fbc76a0050a0bf967400132d68d749a61d0c044046ce5525043db437738ec88b4ecef8f4cf7025ef4191b8b568ae17848f408cf1cc22b03f14c4c0b397e13d88e8b9cd3da988ec98db560fab13a115fc2caa0fdd34b4509dbfb281346f7c2d7b7a65ce26d7dbfe3ffc2f3aa7a838717a340a0428b43788d1a40d2a1156d0f568449c2a908855fcda7eff7341d80e3d5d18a7601623d71ad07b613d1a29206aa0013021730d1432943dd497b287451af599930ab614ae0ead18540bfc71e636a405854e579c195c0712b5698be29b495c0565b209114dac15e6c05c2b4d2030a4ad474671a7f2b14f13cc8b1d56f4e3b49d17de3b44c22c053d9f934f2fcb597c49437beedee by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0015 :
    betaHardy (catalogLo (14 : Fin 1000)) * betaHardy (catalogHi (14 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
