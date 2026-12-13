import Fujii.HardyHigh.Row0047Part00
import Fujii.HardyHigh.Row0047Part01
import Fujii.HardyHigh.Row0047Part02
import Fujii.HardyHigh.Row0047Part03
import Fujii.HardyHigh.Row0047Part04
import Fujii.HardyHigh.Row0047Part05
import Fujii.HardyHigh.Row0047Part06
import Fujii.HardyHigh.Row0047Part07
import Fujii.HardyHigh.Row0047Part08
import Fujii.HardyHigh.Row0047Part09
import Fujii.HardyHigh.Row0047Part10
import Fujii.HardyHigh.Row0047Part11
import Fujii.HardyHigh.Row0047Part12
import Fujii.HardyHigh.Row0047Part13
import Fujii.HardyHigh.Row0047Part14
import Fujii.HardyHigh.Row0047Part15
import Fujii.HardyHigh.Row0047Part16
import Fujii.HardyHigh.Row0047Part17
import Fujii.HardyHigh.Row0047Part18
import Fujii.HardyHigh.Row0047Part19
import Fujii.HardyHigh.Row0047Part20
import Fujii.HardyHigh.Row0047Part21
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
  ⟨highNodesPart00, Row0047Part00.lo⟩,
  ⟨highNodesPart01, Row0047Part01.lo⟩,
  ⟨highNodesPart02, Row0047Part02.lo⟩,
  ⟨highNodesPart03, Row0047Part03.lo⟩,
  ⟨highNodesPart04, Row0047Part04.lo⟩,
  ⟨highNodesPart05, Row0047Part05.lo⟩,
  ⟨highNodesPart06, Row0047Part06.lo⟩,
  ⟨highNodesPart07, Row0047Part07.lo⟩,
  ⟨highNodesPart08, Row0047Part08.lo⟩,
  ⟨highNodesPart09, Row0047Part09.lo⟩,
  ⟨highNodesPart10, Row0047Part10.lo⟩,
  ⟨highNodesPart11, Row0047Part11.lo⟩,
  ⟨highNodesPart12, Row0047Part12.lo⟩,
  ⟨highNodesPart13, Row0047Part13.lo⟩,
  ⟨highNodesPart14, Row0047Part14.lo⟩,
  ⟨highNodesPart15, Row0047Part15.lo⟩,
  ⟨highNodesPart16, Row0047Part16.lo⟩,
  ⟨highNodesPart17, Row0047Part17.lo⟩,
  ⟨highNodesPart18, Row0047Part18.lo⟩,
  ⟨highNodesPart19, Row0047Part19.lo⟩,
  ⟨highNodesPart20, Row0047Part20.lo⟩,
  ⟨highNodesPart21, Row0047Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x5e2aa794c8924424914f58d000376de0786b98158bb958cd8b0f9268a6b8b108bb9a0e7b953845fa81561633fe38cf232392812c139c36105520e021db9c0f71a976ab4a8242aa7c478b30359eeddf002567a551f749d971bfc95fc7ff5810c6621c5703bed8270aeb990ed5bc95d9d6bdecf91ae9e262e7844ae12f68596ae801bbcd8a86a54749188cb4d3330acfb17f42d0813580c0f2ee9f007c5f81c1efe705a925fadefad926578eb139fb64470e0ce872b19aa5ba1af13d8ca518b5c1b2a4053dfdfd47802af98a86371f528b4a2a55c01bba877f687b8749ef2e71114698c5e38e340f42cf47355159be8535bfd9d568e7267907384f6ae6e09fc902afa00b4dece68e774be2b458136d234478a1301454d3c4d10099f5b894e489419fd758ee808b68b9fd1f2773421f9557ab569bed15650c35b344f0fb72ec4685a885d0812cddb9e7dcd7a0c9fd0e833dbbdfd0e9140fb9663568dcac9b168c11c862ef88423f84b645913c8642332f42309593eabc478c6eeeeb23ab5068621edecc96ee41e51b456a77ba8aac4bd508b05d6677ba5981391ae63142220fdd6b9d91556e6c220fcecc0711b475fd3efab8 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0047Part00.lo_sum,
    Row0047Part01.lo_sum,
    Row0047Part02.lo_sum,
    Row0047Part03.lo_sum,
    Row0047Part04.lo_sum,
    Row0047Part05.lo_sum,
    Row0047Part06.lo_sum,
    Row0047Part07.lo_sum,
    Row0047Part08.lo_sum,
    Row0047Part09.lo_sum,
    Row0047Part10.lo_sum,
    Row0047Part11.lo_sum,
    Row0047Part12.lo_sum,
    Row0047Part13.lo_sum,
    Row0047Part14.lo_sum,
    Row0047Part15.lo_sum,
    Row0047Part16.lo_sum,
    Row0047Part17.lo_sum,
    Row0047Part18.lo_sum,
    Row0047Part19.lo_sum,
    Row0047Part20.lo_sum,
    Row0047Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0047Part00.hi⟩,
  ⟨highNodesPart01, Row0047Part01.hi⟩,
  ⟨highNodesPart02, Row0047Part02.hi⟩,
  ⟨highNodesPart03, Row0047Part03.hi⟩,
  ⟨highNodesPart04, Row0047Part04.hi⟩,
  ⟨highNodesPart05, Row0047Part05.hi⟩,
  ⟨highNodesPart06, Row0047Part06.hi⟩,
  ⟨highNodesPart07, Row0047Part07.hi⟩,
  ⟨highNodesPart08, Row0047Part08.hi⟩,
  ⟨highNodesPart09, Row0047Part09.hi⟩,
  ⟨highNodesPart10, Row0047Part10.hi⟩,
  ⟨highNodesPart11, Row0047Part11.hi⟩,
  ⟨highNodesPart12, Row0047Part12.hi⟩,
  ⟨highNodesPart13, Row0047Part13.hi⟩,
  ⟨highNodesPart14, Row0047Part14.hi⟩,
  ⟨highNodesPart15, Row0047Part15.hi⟩,
  ⟨highNodesPart16, Row0047Part16.hi⟩,
  ⟨highNodesPart17, Row0047Part17.hi⟩,
  ⟨highNodesPart18, Row0047Part18.hi⟩,
  ⟨highNodesPart19, Row0047Part19.hi⟩,
  ⟨highNodesPart20, Row0047Part20.hi⟩,
  ⟨highNodesPart21, Row0047Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x5e2aa794c8924424914f58d000376de0786b98158bb958cd8b0f9268a6b8b108bb9a0e7b953845fa81561633fe38cf232392812c139c36105520e021db9c0f71a976ab4a8242aa7c478b30359eeddf002567a551f749d971bfc95fc7ff5810c6621c5703bed8270aeb990ed5bc95d9d6bdecf91ae9e262e7844ae12f68596ae801bbcd8a86a54749188cb4d3330acfb17f42d0813580c0f2ee9f007c5f81c1efe705a925fadefad926578eb139fb64470e0ce872b19aa5ba1af13d8ca518b5c1b2a4053dfdfd47802af98a86371f528b4a2a55c01bba877f687b8749ef2e71114698c5e38e340f42cf47355159be8535bfd9d568e7267907384f6ae6e09fc902afa00b4dece68e774be2b458136d234478a1301454d3c4d10099f5b894e489419fd758ee808b68b9fd1f2773421f9557ab569bed15650c35b344f0fb72ec4685a885d0812cddb9e7dcd7a0c9fd0e833dbbdfd0e9140fb9663568dcac9b168c11c862ef88423f84b645913c8642332f42309593eabc478c6eeeeb23ab5068621edecc96ee41e51b456a77ba8aac4bd508b05d6677ba5981391ae63142220fdd6b9d91556e6c220fcecc0711b475fd3efabd (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0047Part00.hi_sum,
    Row0047Part01.hi_sum,
    Row0047Part02.hi_sum,
    Row0047Part03.hi_sum,
    Row0047Part04.hi_sum,
    Row0047Part05.hi_sum,
    Row0047Part06.hi_sum,
    Row0047Part07.hi_sum,
    Row0047Part08.hi_sum,
    Row0047Part09.hi_sum,
    Row0047Part10.hi_sum,
    Row0047Part11.hi_sum,
    Row0047Part12.hi_sum,
    Row0047Part13.hi_sum,
    Row0047Part14.hi_sum,
    Row0047Part15.hi_sum,
    Row0047Part16.hi_sum,
    Row0047Part17.hi_sum,
    Row0047Part18.hi_sum,
    Row0047Part19.hi_sum,
    Row0047Part20.hi_sum,
    Row0047Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (46 : Fin 1000) = true := by
  have hlo : (rowAt (46 : Fin 1000).val).lo = 0x5e2aa794c8924424914f58d000376de0786b98158bb958cd8b0f9268a6b8b108bb9a0e7b953845fa81561633fe38cf232392812c139c36105520e021db9c0f71a976ab4a8242aa7c478b30359eeddf002567a551f749d971bfc95fc7ff5810c6621c5703bed8270aeb990ed5bc95d9d6bdecf91ae9e262e7844ae12f68596ae801bbcd8a86a54749188cb4d3330acfb17f42d0813580c0f2ee9f007c5f81c1efe705a925fadefad926578eb139fb64470e0ce872b19aa5ba1af13d8ca518b5c1b2a4053dfdfd47802af98a86371f528b4a2a55c01bba877f687b8749ef2e71114698c5e38e340f42cf47355159be8535bfd9d568e7267907384f6ae6e09fc902afa00b4dece68e774be2b458136d234478a1301454d3c4d10099f5b894e489419fd758ee808b68b9fd1f2773421f9557ab569bed15650c35b344f0fb72ec4685a885d0812cddb9e7dcd7a0c9fd0e833dbbdfd0e9140fb9663568dcac9b168c11c862ef88423f84b645913c8642332f42309593eabc478c6eeeeb23ab5068621edecc96ee41e51b456a77ba8aac4bd508b05d6677ba5981391ae63142220fdd6b9d91556e6c220fcecc0711b475fd3efab8 := by decide +kernel
  have hden : bracketDen (focusAt (46 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x5e2aa794c8924424914f58d000376de0786b98158bb958cd8b0f9268a6b8b108bb9a0e7b953845fa81561633fe38cf232392812c139c36105520e021db9c0f71a976ab4a8242aa7c478b30359eeddf002567a551f749d971bfc95fc7ff5810c6621c5703bed8270aeb990ed5bc95d9d6bdecf91ae9e262e7844ae12f68596ae801bbcd8a86a54749188cb4d3330acfb17f42d0813580c0f2ee9f007c5f81c1efe705a925fadefad926578eb139fb64470e0ce872b19aa5ba1af13d8ca518b5c1b2a4053dfdfd47802af98a86371f528b4a2a55c01bba877f687b8749ef2e71114698c5e38e340f42cf47355159be8535bfd9d568e7267907384f6ae6e09fc902afa00b4dece68e774be2b458136d234478a1301454d3c4d10099f5b894e489419fd758ee808b68b9fd1f2773421f9557ab569bed15650c35b344f0fb72ec4685a885d0812cddb9e7dcd7a0c9fd0e833dbbdfd0e9140fb9663568dcac9b168c11c862ef88423f84b645913c8642332f42309593eabc478c6eeeeb23ab5068621edecc96ee41e51b456a77ba8aac4bd508b05d6677ba5981391ae63142220fdd6b9d91556e6c220fcecc0711b475fd3efab8 : ℤ) + 5 = 0x5e2aa794c8924424914f58d000376de0786b98158bb958cd8b0f9268a6b8b108bb9a0e7b953845fa81561633fe38cf232392812c139c36105520e021db9c0f71a976ab4a8242aa7c478b30359eeddf002567a551f749d971bfc95fc7ff5810c6621c5703bed8270aeb990ed5bc95d9d6bdecf91ae9e262e7844ae12f68596ae801bbcd8a86a54749188cb4d3330acfb17f42d0813580c0f2ee9f007c5f81c1efe705a925fadefad926578eb139fb64470e0ce872b19aa5ba1af13d8ca518b5c1b2a4053dfdfd47802af98a86371f528b4a2a55c01bba877f687b8749ef2e71114698c5e38e340f42cf47355159be8535bfd9d568e7267907384f6ae6e09fc902afa00b4dece68e774be2b458136d234478a1301454d3c4d10099f5b894e489419fd758ee808b68b9fd1f2773421f9557ab569bed15650c35b344f0fb72ec4685a885d0812cddb9e7dcd7a0c9fd0e833dbbdfd0e9140fb9663568dcac9b168c11c862ef88423f84b645913c8642332f42309593eabc478c6eeeeb23ab5068621edecc96ee41e51b456a77ba8aac4bd508b05d6677ba5981391ae63142220fdd6b9d91556e6c220fcecc0711b475fd3efabd by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0047 :
    betaHardy (catalogLo (46 : Fin 1000)) * betaHardy (catalogHi (46 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
