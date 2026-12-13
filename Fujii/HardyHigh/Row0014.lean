import Fujii.HardyHigh.Row0014Part00
import Fujii.HardyHigh.Row0014Part01
import Fujii.HardyHigh.Row0014Part02
import Fujii.HardyHigh.Row0014Part03
import Fujii.HardyHigh.Row0014Part04
import Fujii.HardyHigh.Row0014Part05
import Fujii.HardyHigh.Row0014Part06
import Fujii.HardyHigh.Row0014Part07
import Fujii.HardyHigh.Row0014Part08
import Fujii.HardyHigh.Row0014Part09
import Fujii.HardyHigh.Row0014Part10
import Fujii.HardyHigh.Row0014Part11
import Fujii.HardyHigh.Row0014Part12
import Fujii.HardyHigh.Row0014Part13
import Fujii.HardyHigh.Row0014Part14
import Fujii.HardyHigh.Row0014Part15
import Fujii.HardyHigh.Row0014Part16
import Fujii.HardyHigh.Row0014Part17
import Fujii.HardyHigh.Row0014Part18
import Fujii.HardyHigh.Row0014Part19
import Fujii.HardyHigh.Row0014Part20
import Fujii.HardyHigh.Row0014Part21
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
  ⟨highNodesPart00, Row0014Part00.lo⟩,
  ⟨highNodesPart01, Row0014Part01.lo⟩,
  ⟨highNodesPart02, Row0014Part02.lo⟩,
  ⟨highNodesPart03, Row0014Part03.lo⟩,
  ⟨highNodesPart04, Row0014Part04.lo⟩,
  ⟨highNodesPart05, Row0014Part05.lo⟩,
  ⟨highNodesPart06, Row0014Part06.lo⟩,
  ⟨highNodesPart07, Row0014Part07.lo⟩,
  ⟨highNodesPart08, Row0014Part08.lo⟩,
  ⟨highNodesPart09, Row0014Part09.lo⟩,
  ⟨highNodesPart10, Row0014Part10.lo⟩,
  ⟨highNodesPart11, Row0014Part11.lo⟩,
  ⟨highNodesPart12, Row0014Part12.lo⟩,
  ⟨highNodesPart13, Row0014Part13.lo⟩,
  ⟨highNodesPart14, Row0014Part14.lo⟩,
  ⟨highNodesPart15, Row0014Part15.lo⟩,
  ⟨highNodesPart16, Row0014Part16.lo⟩,
  ⟨highNodesPart17, Row0014Part17.lo⟩,
  ⟨highNodesPart18, Row0014Part18.lo⟩,
  ⟨highNodesPart19, Row0014Part19.lo⟩,
  ⟨highNodesPart20, Row0014Part20.lo⟩,
  ⟨highNodesPart21, Row0014Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x26830d651fbf527b9d43428a2d9bbcec7b2427fa10e181f4ab037024f7a5e6d40b2d704338481e5258a7918b55527b9499dd2400fe4c9759d598cac59c1c5c99cf9471751b50d58aaa7cae06617e3671ceb67a5ee30961dd4ed6e4c6bdfca5ee3b62490aa4129a4d83f241a51bae57fbf812b2f8d102483fa7488b323c0a8a5146a1dc9a155fbe8e4bca1eeab7882b9e88ec907c03edcd609ea4c03bebcbbbc22c8db48840569bc25de588a288564d4b38929c9b9b33ff097094f3864d1ac02bafd3a33be36a88e79f70af8d582d0896bcc90a48814b33b48208b70c8a98e32b1bf0a5ef85c14763fecf0cc3cb734d80f5a173a1d164128ba7f585db3c4cb95eef0d380efaadfa235dbd4f986bb2613419aa9687eaefabee9b9fbe0eadc51384d29dbd7eb7c84ae87061b5318cfc40d9a1e7e56464ea20ee63aaf4c30ee65e2a3e8bdf7680779a1aa3d7c753bbcdbc02948c889756c0584190d801ab76da06656700825fd8ee9c1cfcfb12f861097709a88f5d2ef98fae93ca39c166751025bda0f0ae5f1c8a561127cd3828a06a6d41be85652fb970642d0ce0d723e4204af3fc9067a8e29aabbccd7424050abb767e54 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0014Part00.lo_sum,
    Row0014Part01.lo_sum,
    Row0014Part02.lo_sum,
    Row0014Part03.lo_sum,
    Row0014Part04.lo_sum,
    Row0014Part05.lo_sum,
    Row0014Part06.lo_sum,
    Row0014Part07.lo_sum,
    Row0014Part08.lo_sum,
    Row0014Part09.lo_sum,
    Row0014Part10.lo_sum,
    Row0014Part11.lo_sum,
    Row0014Part12.lo_sum,
    Row0014Part13.lo_sum,
    Row0014Part14.lo_sum,
    Row0014Part15.lo_sum,
    Row0014Part16.lo_sum,
    Row0014Part17.lo_sum,
    Row0014Part18.lo_sum,
    Row0014Part19.lo_sum,
    Row0014Part20.lo_sum,
    Row0014Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0014Part00.hi⟩,
  ⟨highNodesPart01, Row0014Part01.hi⟩,
  ⟨highNodesPart02, Row0014Part02.hi⟩,
  ⟨highNodesPart03, Row0014Part03.hi⟩,
  ⟨highNodesPart04, Row0014Part04.hi⟩,
  ⟨highNodesPart05, Row0014Part05.hi⟩,
  ⟨highNodesPart06, Row0014Part06.hi⟩,
  ⟨highNodesPart07, Row0014Part07.hi⟩,
  ⟨highNodesPart08, Row0014Part08.hi⟩,
  ⟨highNodesPart09, Row0014Part09.hi⟩,
  ⟨highNodesPart10, Row0014Part10.hi⟩,
  ⟨highNodesPart11, Row0014Part11.hi⟩,
  ⟨highNodesPart12, Row0014Part12.hi⟩,
  ⟨highNodesPart13, Row0014Part13.hi⟩,
  ⟨highNodesPart14, Row0014Part14.hi⟩,
  ⟨highNodesPart15, Row0014Part15.hi⟩,
  ⟨highNodesPart16, Row0014Part16.hi⟩,
  ⟨highNodesPart17, Row0014Part17.hi⟩,
  ⟨highNodesPart18, Row0014Part18.hi⟩,
  ⟨highNodesPart19, Row0014Part19.hi⟩,
  ⟨highNodesPart20, Row0014Part20.hi⟩,
  ⟨highNodesPart21, Row0014Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x26830d651fbf527b9d43428a2d9bbcec7b2427fa10e181f4ab037024f7a5e6d40b2d704338481e5258a7918b55527b9499dd2400fe4c9759d598cac59c1c5c99cf9471751b50d58aaa7cae06617e3671ceb67a5ee30961dd4ed6e4c6bdfca5ee3b62490aa4129a4d83f241a51bae57fbf812b2f8d102483fa7488b323c0a8a5146a1dc9a155fbe8e4bca1eeab7882b9e88ec907c03edcd609ea4c03bebcbbbc22c8db48840569bc25de588a288564d4b38929c9b9b33ff097094f3864d1ac02bafd3a33be36a88e79f70af8d582d0896bcc90a48814b33b48208b70c8a98e32b1bf0a5ef85c14763fecf0cc3cb734d80f5a173a1d164128ba7f585db3c4cb95eef0d380efaadfa235dbd4f986bb2613419aa9687eaefabee9b9fbe0eadc51384d29dbd7eb7c84ae87061b5318cfc40d9a1e7e56464ea20ee63aaf4c30ee65e2a3e8bdf7680779a1aa3d7c753bbcdbc02948c889756c0584190d801ab76da06656700825fd8ee9c1cfcfb12f861097709a88f5d2ef98fae93ca39c166751025bda0f0ae5f1c8a561127cd3828a06a6d41be85652fb970642d0ce0d723e4204af3fc9067a8e29aabbccd7424050abb767e59 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0014Part00.hi_sum,
    Row0014Part01.hi_sum,
    Row0014Part02.hi_sum,
    Row0014Part03.hi_sum,
    Row0014Part04.hi_sum,
    Row0014Part05.hi_sum,
    Row0014Part06.hi_sum,
    Row0014Part07.hi_sum,
    Row0014Part08.hi_sum,
    Row0014Part09.hi_sum,
    Row0014Part10.hi_sum,
    Row0014Part11.hi_sum,
    Row0014Part12.hi_sum,
    Row0014Part13.hi_sum,
    Row0014Part14.hi_sum,
    Row0014Part15.hi_sum,
    Row0014Part16.hi_sum,
    Row0014Part17.hi_sum,
    Row0014Part18.hi_sum,
    Row0014Part19.hi_sum,
    Row0014Part20.hi_sum,
    Row0014Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (13 : Fin 1000) = true := by
  have hlo : (rowAt (13 : Fin 1000).val).lo = 0x26830d651fbf527b9d43428a2d9bbcec7b2427fa10e181f4ab037024f7a5e6d40b2d704338481e5258a7918b55527b9499dd2400fe4c9759d598cac59c1c5c99cf9471751b50d58aaa7cae06617e3671ceb67a5ee30961dd4ed6e4c6bdfca5ee3b62490aa4129a4d83f241a51bae57fbf812b2f8d102483fa7488b323c0a8a5146a1dc9a155fbe8e4bca1eeab7882b9e88ec907c03edcd609ea4c03bebcbbbc22c8db48840569bc25de588a288564d4b38929c9b9b33ff097094f3864d1ac02bafd3a33be36a88e79f70af8d582d0896bcc90a48814b33b48208b70c8a98e32b1bf0a5ef85c14763fecf0cc3cb734d80f5a173a1d164128ba7f585db3c4cb95eef0d380efaadfa235dbd4f986bb2613419aa9687eaefabee9b9fbe0eadc51384d29dbd7eb7c84ae87061b5318cfc40d9a1e7e56464ea20ee63aaf4c30ee65e2a3e8bdf7680779a1aa3d7c753bbcdbc02948c889756c0584190d801ab76da06656700825fd8ee9c1cfcfb12f861097709a88f5d2ef98fae93ca39c166751025bda0f0ae5f1c8a561127cd3828a06a6d41be85652fb970642d0ce0d723e4204af3fc9067a8e29aabbccd7424050abb767e54 := by decide +kernel
  have hden : bracketDen (focusAt (13 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x26830d651fbf527b9d43428a2d9bbcec7b2427fa10e181f4ab037024f7a5e6d40b2d704338481e5258a7918b55527b9499dd2400fe4c9759d598cac59c1c5c99cf9471751b50d58aaa7cae06617e3671ceb67a5ee30961dd4ed6e4c6bdfca5ee3b62490aa4129a4d83f241a51bae57fbf812b2f8d102483fa7488b323c0a8a5146a1dc9a155fbe8e4bca1eeab7882b9e88ec907c03edcd609ea4c03bebcbbbc22c8db48840569bc25de588a288564d4b38929c9b9b33ff097094f3864d1ac02bafd3a33be36a88e79f70af8d582d0896bcc90a48814b33b48208b70c8a98e32b1bf0a5ef85c14763fecf0cc3cb734d80f5a173a1d164128ba7f585db3c4cb95eef0d380efaadfa235dbd4f986bb2613419aa9687eaefabee9b9fbe0eadc51384d29dbd7eb7c84ae87061b5318cfc40d9a1e7e56464ea20ee63aaf4c30ee65e2a3e8bdf7680779a1aa3d7c753bbcdbc02948c889756c0584190d801ab76da06656700825fd8ee9c1cfcfb12f861097709a88f5d2ef98fae93ca39c166751025bda0f0ae5f1c8a561127cd3828a06a6d41be85652fb970642d0ce0d723e4204af3fc9067a8e29aabbccd7424050abb767e54 : ℤ) + 5 = 0x26830d651fbf527b9d43428a2d9bbcec7b2427fa10e181f4ab037024f7a5e6d40b2d704338481e5258a7918b55527b9499dd2400fe4c9759d598cac59c1c5c99cf9471751b50d58aaa7cae06617e3671ceb67a5ee30961dd4ed6e4c6bdfca5ee3b62490aa4129a4d83f241a51bae57fbf812b2f8d102483fa7488b323c0a8a5146a1dc9a155fbe8e4bca1eeab7882b9e88ec907c03edcd609ea4c03bebcbbbc22c8db48840569bc25de588a288564d4b38929c9b9b33ff097094f3864d1ac02bafd3a33be36a88e79f70af8d582d0896bcc90a48814b33b48208b70c8a98e32b1bf0a5ef85c14763fecf0cc3cb734d80f5a173a1d164128ba7f585db3c4cb95eef0d380efaadfa235dbd4f986bb2613419aa9687eaefabee9b9fbe0eadc51384d29dbd7eb7c84ae87061b5318cfc40d9a1e7e56464ea20ee63aaf4c30ee65e2a3e8bdf7680779a1aa3d7c753bbcdbc02948c889756c0584190d801ab76da06656700825fd8ee9c1cfcfb12f861097709a88f5d2ef98fae93ca39c166751025bda0f0ae5f1c8a561127cd3828a06a6d41be85652fb970642d0ce0d723e4204af3fc9067a8e29aabbccd7424050abb767e59 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0014 :
    betaHardy (catalogLo (13 : Fin 1000)) * betaHardy (catalogHi (13 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
