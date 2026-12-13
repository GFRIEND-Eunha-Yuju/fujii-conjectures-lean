import Fujii.HardyHigh.Row0155Part00
import Fujii.HardyHigh.Row0155Part01
import Fujii.HardyHigh.Row0155Part02
import Fujii.HardyHigh.Row0155Part03
import Fujii.HardyHigh.Row0155Part04
import Fujii.HardyHigh.Row0155Part05
import Fujii.HardyHigh.Row0155Part06
import Fujii.HardyHigh.Row0155Part07
import Fujii.HardyHigh.Row0155Part08
import Fujii.HardyHigh.Row0155Part09
import Fujii.HardyHigh.Row0155Part10
import Fujii.HardyHigh.Row0155Part11
import Fujii.HardyHigh.Row0155Part12
import Fujii.HardyHigh.Row0155Part13
import Fujii.HardyHigh.Row0155Part14
import Fujii.HardyHigh.Row0155Part15
import Fujii.HardyHigh.Row0155Part16
import Fujii.HardyHigh.Row0155Part17
import Fujii.HardyHigh.Row0155Part18
import Fujii.HardyHigh.Row0155Part19
import Fujii.HardyHigh.Row0155Part20
import Fujii.HardyHigh.Row0155Part21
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
  ⟨highNodesPart00, Row0155Part00.lo⟩,
  ⟨highNodesPart01, Row0155Part01.lo⟩,
  ⟨highNodesPart02, Row0155Part02.lo⟩,
  ⟨highNodesPart03, Row0155Part03.lo⟩,
  ⟨highNodesPart04, Row0155Part04.lo⟩,
  ⟨highNodesPart05, Row0155Part05.lo⟩,
  ⟨highNodesPart06, Row0155Part06.lo⟩,
  ⟨highNodesPart07, Row0155Part07.lo⟩,
  ⟨highNodesPart08, Row0155Part08.lo⟩,
  ⟨highNodesPart09, Row0155Part09.lo⟩,
  ⟨highNodesPart10, Row0155Part10.lo⟩,
  ⟨highNodesPart11, Row0155Part11.lo⟩,
  ⟨highNodesPart12, Row0155Part12.lo⟩,
  ⟨highNodesPart13, Row0155Part13.lo⟩,
  ⟨highNodesPart14, Row0155Part14.lo⟩,
  ⟨highNodesPart15, Row0155Part15.lo⟩,
  ⟨highNodesPart16, Row0155Part16.lo⟩,
  ⟨highNodesPart17, Row0155Part17.lo⟩,
  ⟨highNodesPart18, Row0155Part18.lo⟩,
  ⟨highNodesPart19, Row0155Part19.lo⟩,
  ⟨highNodesPart20, Row0155Part20.lo⟩,
  ⟨highNodesPart21, Row0155Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf0a07024a894c59c9f6e7ee4b652786409cbf35b66dee981a13b1a369ad92f8add466ea48df86de25a4a3ab201bd17ef4a7a10253f9e37881564cbdadbdf2879fa2a26711edc4c3534d4012ced8e7ab1de255ed9cef6bc36705f2ec3fe59d1dd9939b9b60b3e520453153a3d9c88c6168dedb46173df4430f3995983dde10ce9b008145e0aaf6baa8a80a50c8aea5d606d02c0414040b4941e3a2f2e5a2134d81accd4aa34c7b6293ed0665721c82b24b509aebb4c4262f725957eff28c8c6ec14a2494c37496f5e2137db572b6a562d4cd70d69e714a47291ac5728f400b2b1d1d4e2acc829bac971e40184408803246c08647debdeb0e13bb9ad4b81c090257e7a8f22f305b27c3f4f69709721942251a4306e918ad2b7537c760ad2b7d0a1b9eff787fb695284e6faead3470fd53267f0e14a23aa03a57b4e007260f1969cf07ead3024892da694e540e39762073ff635d060bd64c17a6cc28fa294dbb509ece32bced8461c7e2f0a190b39b44aed114c765e758d05f343ceeaff1aa761e4584062e2468d0940904e5b3e5b9685c5eafed48fa407e1550dd9f53962f6fe332eecc0dd6c89657b86e44b288afc5e5662 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0155Part00.lo_sum,
    Row0155Part01.lo_sum,
    Row0155Part02.lo_sum,
    Row0155Part03.lo_sum,
    Row0155Part04.lo_sum,
    Row0155Part05.lo_sum,
    Row0155Part06.lo_sum,
    Row0155Part07.lo_sum,
    Row0155Part08.lo_sum,
    Row0155Part09.lo_sum,
    Row0155Part10.lo_sum,
    Row0155Part11.lo_sum,
    Row0155Part12.lo_sum,
    Row0155Part13.lo_sum,
    Row0155Part14.lo_sum,
    Row0155Part15.lo_sum,
    Row0155Part16.lo_sum,
    Row0155Part17.lo_sum,
    Row0155Part18.lo_sum,
    Row0155Part19.lo_sum,
    Row0155Part20.lo_sum,
    Row0155Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0155Part00.hi⟩,
  ⟨highNodesPart01, Row0155Part01.hi⟩,
  ⟨highNodesPart02, Row0155Part02.hi⟩,
  ⟨highNodesPart03, Row0155Part03.hi⟩,
  ⟨highNodesPart04, Row0155Part04.hi⟩,
  ⟨highNodesPart05, Row0155Part05.hi⟩,
  ⟨highNodesPart06, Row0155Part06.hi⟩,
  ⟨highNodesPart07, Row0155Part07.hi⟩,
  ⟨highNodesPart08, Row0155Part08.hi⟩,
  ⟨highNodesPart09, Row0155Part09.hi⟩,
  ⟨highNodesPart10, Row0155Part10.hi⟩,
  ⟨highNodesPart11, Row0155Part11.hi⟩,
  ⟨highNodesPart12, Row0155Part12.hi⟩,
  ⟨highNodesPart13, Row0155Part13.hi⟩,
  ⟨highNodesPart14, Row0155Part14.hi⟩,
  ⟨highNodesPart15, Row0155Part15.hi⟩,
  ⟨highNodesPart16, Row0155Part16.hi⟩,
  ⟨highNodesPart17, Row0155Part17.hi⟩,
  ⟨highNodesPart18, Row0155Part18.hi⟩,
  ⟨highNodesPart19, Row0155Part19.hi⟩,
  ⟨highNodesPart20, Row0155Part20.hi⟩,
  ⟨highNodesPart21, Row0155Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf0a07024a894c59c9f6e7ee4b652786409cbf35b66dee981a13b1a369ad92f8add466ea48df86de25a4a3ab201bd17ef4a7a10253f9e37881564cbdadbdf2879fa2a26711edc4c3534d4012ced8e7ab1de255ed9cef6bc36705f2ec3fe59d1dd9939b9b60b3e520453153a3d9c88c6168dedb46173df4430f3995983dde10ce9b008145e0aaf6baa8a80a50c8aea5d606d02c0414040b4941e3a2f2e5a2134d81accd4aa34c7b6293ed0665721c82b24b509aebb4c4262f725957eff28c8c6ec14a2494c37496f5e2137db572b6a562d4cd70d69e714a47291ac5728f400b2b1d1d4e2acc829bac971e40184408803246c08647debdeb0e13bb9ad4b81c090257e7a8f22f305b27c3f4f69709721942251a4306e918ad2b7537c760ad2b7d0a1b9eff787fb695284e6faead3470fd53267f0e14a23aa03a57b4e007260f1969cf07ead3024892da694e540e39762073ff635d060bd64c17a6cc28fa294dbb509ece32bced8461c7e2f0a190b39b44aed114c765e758d05f343ceeaff1aa761e4584062e2468d0940904e5b3e5b9685c5eafed48fa407e1550dd9f53962f6fe332eecc0dd6c89657b86e44b288afc5e5667 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0155Part00.hi_sum,
    Row0155Part01.hi_sum,
    Row0155Part02.hi_sum,
    Row0155Part03.hi_sum,
    Row0155Part04.hi_sum,
    Row0155Part05.hi_sum,
    Row0155Part06.hi_sum,
    Row0155Part07.hi_sum,
    Row0155Part08.hi_sum,
    Row0155Part09.hi_sum,
    Row0155Part10.hi_sum,
    Row0155Part11.hi_sum,
    Row0155Part12.hi_sum,
    Row0155Part13.hi_sum,
    Row0155Part14.hi_sum,
    Row0155Part15.hi_sum,
    Row0155Part16.hi_sum,
    Row0155Part17.hi_sum,
    Row0155Part18.hi_sum,
    Row0155Part19.hi_sum,
    Row0155Part20.hi_sum,
    Row0155Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (154 : Fin 1000) = true := by
  have hlo : (rowAt (154 : Fin 1000).val).lo = 0xf0a07024a894c59c9f6e7ee4b652786409cbf35b66dee981a13b1a369ad92f8add466ea48df86de25a4a3ab201bd17ef4a7a10253f9e37881564cbdadbdf2879fa2a26711edc4c3534d4012ced8e7ab1de255ed9cef6bc36705f2ec3fe59d1dd9939b9b60b3e520453153a3d9c88c6168dedb46173df4430f3995983dde10ce9b008145e0aaf6baa8a80a50c8aea5d606d02c0414040b4941e3a2f2e5a2134d81accd4aa34c7b6293ed0665721c82b24b509aebb4c4262f725957eff28c8c6ec14a2494c37496f5e2137db572b6a562d4cd70d69e714a47291ac5728f400b2b1d1d4e2acc829bac971e40184408803246c08647debdeb0e13bb9ad4b81c090257e7a8f22f305b27c3f4f69709721942251a4306e918ad2b7537c760ad2b7d0a1b9eff787fb695284e6faead3470fd53267f0e14a23aa03a57b4e007260f1969cf07ead3024892da694e540e39762073ff635d060bd64c17a6cc28fa294dbb509ece32bced8461c7e2f0a190b39b44aed114c765e758d05f343ceeaff1aa761e4584062e2468d0940904e5b3e5b9685c5eafed48fa407e1550dd9f53962f6fe332eecc0dd6c89657b86e44b288afc5e5662 := by decide +kernel
  have hden : bracketDen (focusAt (154 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf0a07024a894c59c9f6e7ee4b652786409cbf35b66dee981a13b1a369ad92f8add466ea48df86de25a4a3ab201bd17ef4a7a10253f9e37881564cbdadbdf2879fa2a26711edc4c3534d4012ced8e7ab1de255ed9cef6bc36705f2ec3fe59d1dd9939b9b60b3e520453153a3d9c88c6168dedb46173df4430f3995983dde10ce9b008145e0aaf6baa8a80a50c8aea5d606d02c0414040b4941e3a2f2e5a2134d81accd4aa34c7b6293ed0665721c82b24b509aebb4c4262f725957eff28c8c6ec14a2494c37496f5e2137db572b6a562d4cd70d69e714a47291ac5728f400b2b1d1d4e2acc829bac971e40184408803246c08647debdeb0e13bb9ad4b81c090257e7a8f22f305b27c3f4f69709721942251a4306e918ad2b7537c760ad2b7d0a1b9eff787fb695284e6faead3470fd53267f0e14a23aa03a57b4e007260f1969cf07ead3024892da694e540e39762073ff635d060bd64c17a6cc28fa294dbb509ece32bced8461c7e2f0a190b39b44aed114c765e758d05f343ceeaff1aa761e4584062e2468d0940904e5b3e5b9685c5eafed48fa407e1550dd9f53962f6fe332eecc0dd6c89657b86e44b288afc5e5662 : ℤ) + 5 = 0xf0a07024a894c59c9f6e7ee4b652786409cbf35b66dee981a13b1a369ad92f8add466ea48df86de25a4a3ab201bd17ef4a7a10253f9e37881564cbdadbdf2879fa2a26711edc4c3534d4012ced8e7ab1de255ed9cef6bc36705f2ec3fe59d1dd9939b9b60b3e520453153a3d9c88c6168dedb46173df4430f3995983dde10ce9b008145e0aaf6baa8a80a50c8aea5d606d02c0414040b4941e3a2f2e5a2134d81accd4aa34c7b6293ed0665721c82b24b509aebb4c4262f725957eff28c8c6ec14a2494c37496f5e2137db572b6a562d4cd70d69e714a47291ac5728f400b2b1d1d4e2acc829bac971e40184408803246c08647debdeb0e13bb9ad4b81c090257e7a8f22f305b27c3f4f69709721942251a4306e918ad2b7537c760ad2b7d0a1b9eff787fb695284e6faead3470fd53267f0e14a23aa03a57b4e007260f1969cf07ead3024892da694e540e39762073ff635d060bd64c17a6cc28fa294dbb509ece32bced8461c7e2f0a190b39b44aed114c765e758d05f343ceeaff1aa761e4584062e2468d0940904e5b3e5b9685c5eafed48fa407e1550dd9f53962f6fe332eecc0dd6c89657b86e44b288afc5e5667 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0155 :
    betaHardy (catalogLo (154 : Fin 1000)) * betaHardy (catalogHi (154 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
