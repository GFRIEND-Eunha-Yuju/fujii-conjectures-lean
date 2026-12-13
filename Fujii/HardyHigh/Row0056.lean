import Fujii.HardyHigh.Row0056Part00
import Fujii.HardyHigh.Row0056Part01
import Fujii.HardyHigh.Row0056Part02
import Fujii.HardyHigh.Row0056Part03
import Fujii.HardyHigh.Row0056Part04
import Fujii.HardyHigh.Row0056Part05
import Fujii.HardyHigh.Row0056Part06
import Fujii.HardyHigh.Row0056Part07
import Fujii.HardyHigh.Row0056Part08
import Fujii.HardyHigh.Row0056Part09
import Fujii.HardyHigh.Row0056Part10
import Fujii.HardyHigh.Row0056Part11
import Fujii.HardyHigh.Row0056Part12
import Fujii.HardyHigh.Row0056Part13
import Fujii.HardyHigh.Row0056Part14
import Fujii.HardyHigh.Row0056Part15
import Fujii.HardyHigh.Row0056Part16
import Fujii.HardyHigh.Row0056Part17
import Fujii.HardyHigh.Row0056Part18
import Fujii.HardyHigh.Row0056Part19
import Fujii.HardyHigh.Row0056Part20
import Fujii.HardyHigh.Row0056Part21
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
  ⟨highNodesPart00, Row0056Part00.lo⟩,
  ⟨highNodesPart01, Row0056Part01.lo⟩,
  ⟨highNodesPart02, Row0056Part02.lo⟩,
  ⟨highNodesPart03, Row0056Part03.lo⟩,
  ⟨highNodesPart04, Row0056Part04.lo⟩,
  ⟨highNodesPart05, Row0056Part05.lo⟩,
  ⟨highNodesPart06, Row0056Part06.lo⟩,
  ⟨highNodesPart07, Row0056Part07.lo⟩,
  ⟨highNodesPart08, Row0056Part08.lo⟩,
  ⟨highNodesPart09, Row0056Part09.lo⟩,
  ⟨highNodesPart10, Row0056Part10.lo⟩,
  ⟨highNodesPart11, Row0056Part11.lo⟩,
  ⟨highNodesPart12, Row0056Part12.lo⟩,
  ⟨highNodesPart13, Row0056Part13.lo⟩,
  ⟨highNodesPart14, Row0056Part14.lo⟩,
  ⟨highNodesPart15, Row0056Part15.lo⟩,
  ⟨highNodesPart16, Row0056Part16.lo⟩,
  ⟨highNodesPart17, Row0056Part17.lo⟩,
  ⟨highNodesPart18, Row0056Part18.lo⟩,
  ⟨highNodesPart19, Row0056Part19.lo⟩,
  ⟨highNodesPart20, Row0056Part20.lo⟩,
  ⟨highNodesPart21, Row0056Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x6bb0b16781b9e5c40468f0c7eb472b2d7f06f87173b3fb311ca153a64d7b90f3906dfb3aaa218af41f2a77d00490273b6bfe2cdd14e194b2f848b6dab6e737faed26fade7d786727b9a5a38613aa9cc9805424592a979e24398ffe8bb4e1d6a024d9a8e7b0dd829e2159e5b5205da9d826e23b7b7b134bac2a8225a162c87ee23021d82f38a063e32a50e3581eb62cfd8213a9afb1788e94baf851f7aa1dd5b1deb286f589320715018bff69e30042b8217cbf4ef6c1bcce81ca8163dbef3242e670f7482af6c26095e10d00626f934ea14251079b698517dee6615247e8879df56a1def5f4f19d4ff9155f3f4e609e427e8fd28626e124dc279f4bf1c1c4f7353350378821d2af79aa75b727744d66c2471d34dd9ac6440fb43dc44d5ee6cef6e5e6bd18ecbf1ccd1618621681c9f5152fdb2fdf469d26c7cd426f81a0eaf5f99c0920f842f9b2def064cf5553fd6419b6eb03f109f367c83ca7224e4191d8e41ae4559fc7fcc71dff57245e194322d58f995e16ab31528f52d2eea92aaba75d8a65341efa629fb5ca8496a6840919d087338017ef30978ddce15cb0eba543adb4a2d06b015af4dd800b6b3f6ff853a1d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0056Part00.lo_sum,
    Row0056Part01.lo_sum,
    Row0056Part02.lo_sum,
    Row0056Part03.lo_sum,
    Row0056Part04.lo_sum,
    Row0056Part05.lo_sum,
    Row0056Part06.lo_sum,
    Row0056Part07.lo_sum,
    Row0056Part08.lo_sum,
    Row0056Part09.lo_sum,
    Row0056Part10.lo_sum,
    Row0056Part11.lo_sum,
    Row0056Part12.lo_sum,
    Row0056Part13.lo_sum,
    Row0056Part14.lo_sum,
    Row0056Part15.lo_sum,
    Row0056Part16.lo_sum,
    Row0056Part17.lo_sum,
    Row0056Part18.lo_sum,
    Row0056Part19.lo_sum,
    Row0056Part20.lo_sum,
    Row0056Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0056Part00.hi⟩,
  ⟨highNodesPart01, Row0056Part01.hi⟩,
  ⟨highNodesPart02, Row0056Part02.hi⟩,
  ⟨highNodesPart03, Row0056Part03.hi⟩,
  ⟨highNodesPart04, Row0056Part04.hi⟩,
  ⟨highNodesPart05, Row0056Part05.hi⟩,
  ⟨highNodesPart06, Row0056Part06.hi⟩,
  ⟨highNodesPart07, Row0056Part07.hi⟩,
  ⟨highNodesPart08, Row0056Part08.hi⟩,
  ⟨highNodesPart09, Row0056Part09.hi⟩,
  ⟨highNodesPart10, Row0056Part10.hi⟩,
  ⟨highNodesPart11, Row0056Part11.hi⟩,
  ⟨highNodesPart12, Row0056Part12.hi⟩,
  ⟨highNodesPart13, Row0056Part13.hi⟩,
  ⟨highNodesPart14, Row0056Part14.hi⟩,
  ⟨highNodesPart15, Row0056Part15.hi⟩,
  ⟨highNodesPart16, Row0056Part16.hi⟩,
  ⟨highNodesPart17, Row0056Part17.hi⟩,
  ⟨highNodesPart18, Row0056Part18.hi⟩,
  ⟨highNodesPart19, Row0056Part19.hi⟩,
  ⟨highNodesPart20, Row0056Part20.hi⟩,
  ⟨highNodesPart21, Row0056Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x6bb0b16781b9e5c40468f0c7eb472b2d7f06f87173b3fb311ca153a64d7b90f3906dfb3aaa218af41f2a77d00490273b6bfe2cdd14e194b2f848b6dab6e737faed26fade7d786727b9a5a38613aa9cc9805424592a979e24398ffe8bb4e1d6a024d9a8e7b0dd829e2159e5b5205da9d826e23b7b7b134bac2a8225a162c87ee23021d82f38a063e32a50e3581eb62cfd8213a9afb1788e94baf851f7aa1dd5b1deb286f589320715018bff69e30042b8217cbf4ef6c1bcce81ca8163dbef3242e670f7482af6c26095e10d00626f934ea14251079b698517dee6615247e8879df56a1def5f4f19d4ff9155f3f4e609e427e8fd28626e124dc279f4bf1c1c4f7353350378821d2af79aa75b727744d66c2471d34dd9ac6440fb43dc44d5ee6cef6e5e6bd18ecbf1ccd1618621681c9f5152fdb2fdf469d26c7cd426f81a0eaf5f99c0920f842f9b2def064cf5553fd6419b6eb03f109f367c83ca7224e4191d8e41ae4559fc7fcc71dff57245e194322d58f995e16ab31528f52d2eea92aaba75d8a65341efa629fb5ca8496a6840919d087338017ef30978ddce15cb0eba543adb4a2d06b015af4dd800b6b3f6ff853a22 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0056Part00.hi_sum,
    Row0056Part01.hi_sum,
    Row0056Part02.hi_sum,
    Row0056Part03.hi_sum,
    Row0056Part04.hi_sum,
    Row0056Part05.hi_sum,
    Row0056Part06.hi_sum,
    Row0056Part07.hi_sum,
    Row0056Part08.hi_sum,
    Row0056Part09.hi_sum,
    Row0056Part10.hi_sum,
    Row0056Part11.hi_sum,
    Row0056Part12.hi_sum,
    Row0056Part13.hi_sum,
    Row0056Part14.hi_sum,
    Row0056Part15.hi_sum,
    Row0056Part16.hi_sum,
    Row0056Part17.hi_sum,
    Row0056Part18.hi_sum,
    Row0056Part19.hi_sum,
    Row0056Part20.hi_sum,
    Row0056Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (55 : Fin 1000) = true := by
  have hlo : (rowAt (55 : Fin 1000).val).lo = 0x6bb0b16781b9e5c40468f0c7eb472b2d7f06f87173b3fb311ca153a64d7b90f3906dfb3aaa218af41f2a77d00490273b6bfe2cdd14e194b2f848b6dab6e737faed26fade7d786727b9a5a38613aa9cc9805424592a979e24398ffe8bb4e1d6a024d9a8e7b0dd829e2159e5b5205da9d826e23b7b7b134bac2a8225a162c87ee23021d82f38a063e32a50e3581eb62cfd8213a9afb1788e94baf851f7aa1dd5b1deb286f589320715018bff69e30042b8217cbf4ef6c1bcce81ca8163dbef3242e670f7482af6c26095e10d00626f934ea14251079b698517dee6615247e8879df56a1def5f4f19d4ff9155f3f4e609e427e8fd28626e124dc279f4bf1c1c4f7353350378821d2af79aa75b727744d66c2471d34dd9ac6440fb43dc44d5ee6cef6e5e6bd18ecbf1ccd1618621681c9f5152fdb2fdf469d26c7cd426f81a0eaf5f99c0920f842f9b2def064cf5553fd6419b6eb03f109f367c83ca7224e4191d8e41ae4559fc7fcc71dff57245e194322d58f995e16ab31528f52d2eea92aaba75d8a65341efa629fb5ca8496a6840919d087338017ef30978ddce15cb0eba543adb4a2d06b015af4dd800b6b3f6ff853a1d := by decide +kernel
  have hden : bracketDen (focusAt (55 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x6bb0b16781b9e5c40468f0c7eb472b2d7f06f87173b3fb311ca153a64d7b90f3906dfb3aaa218af41f2a77d00490273b6bfe2cdd14e194b2f848b6dab6e737faed26fade7d786727b9a5a38613aa9cc9805424592a979e24398ffe8bb4e1d6a024d9a8e7b0dd829e2159e5b5205da9d826e23b7b7b134bac2a8225a162c87ee23021d82f38a063e32a50e3581eb62cfd8213a9afb1788e94baf851f7aa1dd5b1deb286f589320715018bff69e30042b8217cbf4ef6c1bcce81ca8163dbef3242e670f7482af6c26095e10d00626f934ea14251079b698517dee6615247e8879df56a1def5f4f19d4ff9155f3f4e609e427e8fd28626e124dc279f4bf1c1c4f7353350378821d2af79aa75b727744d66c2471d34dd9ac6440fb43dc44d5ee6cef6e5e6bd18ecbf1ccd1618621681c9f5152fdb2fdf469d26c7cd426f81a0eaf5f99c0920f842f9b2def064cf5553fd6419b6eb03f109f367c83ca7224e4191d8e41ae4559fc7fcc71dff57245e194322d58f995e16ab31528f52d2eea92aaba75d8a65341efa629fb5ca8496a6840919d087338017ef30978ddce15cb0eba543adb4a2d06b015af4dd800b6b3f6ff853a1d : ℤ) + 5 = 0x6bb0b16781b9e5c40468f0c7eb472b2d7f06f87173b3fb311ca153a64d7b90f3906dfb3aaa218af41f2a77d00490273b6bfe2cdd14e194b2f848b6dab6e737faed26fade7d786727b9a5a38613aa9cc9805424592a979e24398ffe8bb4e1d6a024d9a8e7b0dd829e2159e5b5205da9d826e23b7b7b134bac2a8225a162c87ee23021d82f38a063e32a50e3581eb62cfd8213a9afb1788e94baf851f7aa1dd5b1deb286f589320715018bff69e30042b8217cbf4ef6c1bcce81ca8163dbef3242e670f7482af6c26095e10d00626f934ea14251079b698517dee6615247e8879df56a1def5f4f19d4ff9155f3f4e609e427e8fd28626e124dc279f4bf1c1c4f7353350378821d2af79aa75b727744d66c2471d34dd9ac6440fb43dc44d5ee6cef6e5e6bd18ecbf1ccd1618621681c9f5152fdb2fdf469d26c7cd426f81a0eaf5f99c0920f842f9b2def064cf5553fd6419b6eb03f109f367c83ca7224e4191d8e41ae4559fc7fcc71dff57245e194322d58f995e16ab31528f52d2eea92aaba75d8a65341efa629fb5ca8496a6840919d087338017ef30978ddce15cb0eba543adb4a2d06b015af4dd800b6b3f6ff853a22 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0056 :
    betaHardy (catalogLo (55 : Fin 1000)) * betaHardy (catalogHi (55 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
