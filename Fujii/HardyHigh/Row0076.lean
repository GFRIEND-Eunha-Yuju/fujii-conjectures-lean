import Fujii.HardyHigh.Row0076Part00
import Fujii.HardyHigh.Row0076Part01
import Fujii.HardyHigh.Row0076Part02
import Fujii.HardyHigh.Row0076Part03
import Fujii.HardyHigh.Row0076Part04
import Fujii.HardyHigh.Row0076Part05
import Fujii.HardyHigh.Row0076Part06
import Fujii.HardyHigh.Row0076Part07
import Fujii.HardyHigh.Row0076Part08
import Fujii.HardyHigh.Row0076Part09
import Fujii.HardyHigh.Row0076Part10
import Fujii.HardyHigh.Row0076Part11
import Fujii.HardyHigh.Row0076Part12
import Fujii.HardyHigh.Row0076Part13
import Fujii.HardyHigh.Row0076Part14
import Fujii.HardyHigh.Row0076Part15
import Fujii.HardyHigh.Row0076Part16
import Fujii.HardyHigh.Row0076Part17
import Fujii.HardyHigh.Row0076Part18
import Fujii.HardyHigh.Row0076Part19
import Fujii.HardyHigh.Row0076Part20
import Fujii.HardyHigh.Row0076Part21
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
  ⟨highNodesPart00, Row0076Part00.lo⟩,
  ⟨highNodesPart01, Row0076Part01.lo⟩,
  ⟨highNodesPart02, Row0076Part02.lo⟩,
  ⟨highNodesPart03, Row0076Part03.lo⟩,
  ⟨highNodesPart04, Row0076Part04.lo⟩,
  ⟨highNodesPart05, Row0076Part05.lo⟩,
  ⟨highNodesPart06, Row0076Part06.lo⟩,
  ⟨highNodesPart07, Row0076Part07.lo⟩,
  ⟨highNodesPart08, Row0076Part08.lo⟩,
  ⟨highNodesPart09, Row0076Part09.lo⟩,
  ⟨highNodesPart10, Row0076Part10.lo⟩,
  ⟨highNodesPart11, Row0076Part11.lo⟩,
  ⟨highNodesPart12, Row0076Part12.lo⟩,
  ⟨highNodesPart13, Row0076Part13.lo⟩,
  ⟨highNodesPart14, Row0076Part14.lo⟩,
  ⟨highNodesPart15, Row0076Part15.lo⟩,
  ⟨highNodesPart16, Row0076Part16.lo⟩,
  ⟨highNodesPart17, Row0076Part17.lo⟩,
  ⟨highNodesPart18, Row0076Part18.lo⟩,
  ⟨highNodesPart19, Row0076Part19.lo⟩,
  ⟨highNodesPart20, Row0076Part20.lo⟩,
  ⟨highNodesPart21, Row0076Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x888c1ca820ad9e7458614b83dc43a101cc11a7fdb0538607b81f650ee99ba735001a70d03a92afd3f0608e08dcd1ad943989d4e383286ff7b9d23ab087491f98d55aa2399d5a5ac366f9f7d2b4b454024e647783dddb18e76d23d4a79fac867eb02afb022ecf684bf946a782a0a727f73afc2d3163a475fad0f5bc663b0ec9479a8be5483b77d11d6e6c33b65388546b6114253e712d43df28b3969d1e9ee2839a0d34886440ac442e6026dba9dbbabae5ca604d896b2b69cc67dfcaa80f4fd1e3f6a2d9fa0edeac2459d219b25539bcc89aa5a586fa94b74f2b4af5dd361571a7a0c504f4a1b2d2d2040c0fedf3dd14d83e5c12b4d4ae34fc7b724bf3e98e4de2690426b84108f20e82f57c8d678d4cdf109f9ac585e2828c682d415da9cc1857d961eec7d1937e7201384f53409c60ad5b40330d446fcba33b3379b56951564c8384d5f7a17de6cd2f5c3c85a25c3d1f66b5544ec2b14c8131ac25773f503d97899cddd312739435631a2f33623f43ec37e67f28cfc6053d5c3e8a0e2bd272f10ea5116046a6fae898bf20b5599f6328ab8f3f030b1a447b781d47853ef125f4693066d8ed5baa30439d8fe34f4474b4 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0076Part00.lo_sum,
    Row0076Part01.lo_sum,
    Row0076Part02.lo_sum,
    Row0076Part03.lo_sum,
    Row0076Part04.lo_sum,
    Row0076Part05.lo_sum,
    Row0076Part06.lo_sum,
    Row0076Part07.lo_sum,
    Row0076Part08.lo_sum,
    Row0076Part09.lo_sum,
    Row0076Part10.lo_sum,
    Row0076Part11.lo_sum,
    Row0076Part12.lo_sum,
    Row0076Part13.lo_sum,
    Row0076Part14.lo_sum,
    Row0076Part15.lo_sum,
    Row0076Part16.lo_sum,
    Row0076Part17.lo_sum,
    Row0076Part18.lo_sum,
    Row0076Part19.lo_sum,
    Row0076Part20.lo_sum,
    Row0076Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0076Part00.hi⟩,
  ⟨highNodesPart01, Row0076Part01.hi⟩,
  ⟨highNodesPart02, Row0076Part02.hi⟩,
  ⟨highNodesPart03, Row0076Part03.hi⟩,
  ⟨highNodesPart04, Row0076Part04.hi⟩,
  ⟨highNodesPart05, Row0076Part05.hi⟩,
  ⟨highNodesPart06, Row0076Part06.hi⟩,
  ⟨highNodesPart07, Row0076Part07.hi⟩,
  ⟨highNodesPart08, Row0076Part08.hi⟩,
  ⟨highNodesPart09, Row0076Part09.hi⟩,
  ⟨highNodesPart10, Row0076Part10.hi⟩,
  ⟨highNodesPart11, Row0076Part11.hi⟩,
  ⟨highNodesPart12, Row0076Part12.hi⟩,
  ⟨highNodesPart13, Row0076Part13.hi⟩,
  ⟨highNodesPart14, Row0076Part14.hi⟩,
  ⟨highNodesPart15, Row0076Part15.hi⟩,
  ⟨highNodesPart16, Row0076Part16.hi⟩,
  ⟨highNodesPart17, Row0076Part17.hi⟩,
  ⟨highNodesPart18, Row0076Part18.hi⟩,
  ⟨highNodesPart19, Row0076Part19.hi⟩,
  ⟨highNodesPart20, Row0076Part20.hi⟩,
  ⟨highNodesPart21, Row0076Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x888c1ca820ad9e7458614b83dc43a101cc11a7fdb0538607b81f650ee99ba735001a70d03a92afd3f0608e08dcd1ad943989d4e383286ff7b9d23ab087491f98d55aa2399d5a5ac366f9f7d2b4b454024e647783dddb18e76d23d4a79fac867eb02afb022ecf684bf946a782a0a727f73afc2d3163a475fad0f5bc663b0ec9479a8be5483b77d11d6e6c33b65388546b6114253e712d43df28b3969d1e9ee2839a0d34886440ac442e6026dba9dbbabae5ca604d896b2b69cc67dfcaa80f4fd1e3f6a2d9fa0edeac2459d219b25539bcc89aa5a586fa94b74f2b4af5dd361571a7a0c504f4a1b2d2d2040c0fedf3dd14d83e5c12b4d4ae34fc7b724bf3e98e4de2690426b84108f20e82f57c8d678d4cdf109f9ac585e2828c682d415da9cc1857d961eec7d1937e7201384f53409c60ad5b40330d446fcba33b3379b56951564c8384d5f7a17de6cd2f5c3c85a25c3d1f66b5544ec2b14c8131ac25773f503d97899cddd312739435631a2f33623f43ec37e67f28cfc6053d5c3e8a0e2bd272f10ea5116046a6fae898bf20b5599f6328ab8f3f030b1a447b781d47853ef125f4693066d8ed5baa30439d8fe34f4474b9 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0076Part00.hi_sum,
    Row0076Part01.hi_sum,
    Row0076Part02.hi_sum,
    Row0076Part03.hi_sum,
    Row0076Part04.hi_sum,
    Row0076Part05.hi_sum,
    Row0076Part06.hi_sum,
    Row0076Part07.hi_sum,
    Row0076Part08.hi_sum,
    Row0076Part09.hi_sum,
    Row0076Part10.hi_sum,
    Row0076Part11.hi_sum,
    Row0076Part12.hi_sum,
    Row0076Part13.hi_sum,
    Row0076Part14.hi_sum,
    Row0076Part15.hi_sum,
    Row0076Part16.hi_sum,
    Row0076Part17.hi_sum,
    Row0076Part18.hi_sum,
    Row0076Part19.hi_sum,
    Row0076Part20.hi_sum,
    Row0076Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (75 : Fin 1000) = true := by
  have hlo : (rowAt (75 : Fin 1000).val).lo = 0x888c1ca820ad9e7458614b83dc43a101cc11a7fdb0538607b81f650ee99ba735001a70d03a92afd3f0608e08dcd1ad943989d4e383286ff7b9d23ab087491f98d55aa2399d5a5ac366f9f7d2b4b454024e647783dddb18e76d23d4a79fac867eb02afb022ecf684bf946a782a0a727f73afc2d3163a475fad0f5bc663b0ec9479a8be5483b77d11d6e6c33b65388546b6114253e712d43df28b3969d1e9ee2839a0d34886440ac442e6026dba9dbbabae5ca604d896b2b69cc67dfcaa80f4fd1e3f6a2d9fa0edeac2459d219b25539bcc89aa5a586fa94b74f2b4af5dd361571a7a0c504f4a1b2d2d2040c0fedf3dd14d83e5c12b4d4ae34fc7b724bf3e98e4de2690426b84108f20e82f57c8d678d4cdf109f9ac585e2828c682d415da9cc1857d961eec7d1937e7201384f53409c60ad5b40330d446fcba33b3379b56951564c8384d5f7a17de6cd2f5c3c85a25c3d1f66b5544ec2b14c8131ac25773f503d97899cddd312739435631a2f33623f43ec37e67f28cfc6053d5c3e8a0e2bd272f10ea5116046a6fae898bf20b5599f6328ab8f3f030b1a447b781d47853ef125f4693066d8ed5baa30439d8fe34f4474b4 := by decide +kernel
  have hden : bracketDen (focusAt (75 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x888c1ca820ad9e7458614b83dc43a101cc11a7fdb0538607b81f650ee99ba735001a70d03a92afd3f0608e08dcd1ad943989d4e383286ff7b9d23ab087491f98d55aa2399d5a5ac366f9f7d2b4b454024e647783dddb18e76d23d4a79fac867eb02afb022ecf684bf946a782a0a727f73afc2d3163a475fad0f5bc663b0ec9479a8be5483b77d11d6e6c33b65388546b6114253e712d43df28b3969d1e9ee2839a0d34886440ac442e6026dba9dbbabae5ca604d896b2b69cc67dfcaa80f4fd1e3f6a2d9fa0edeac2459d219b25539bcc89aa5a586fa94b74f2b4af5dd361571a7a0c504f4a1b2d2d2040c0fedf3dd14d83e5c12b4d4ae34fc7b724bf3e98e4de2690426b84108f20e82f57c8d678d4cdf109f9ac585e2828c682d415da9cc1857d961eec7d1937e7201384f53409c60ad5b40330d446fcba33b3379b56951564c8384d5f7a17de6cd2f5c3c85a25c3d1f66b5544ec2b14c8131ac25773f503d97899cddd312739435631a2f33623f43ec37e67f28cfc6053d5c3e8a0e2bd272f10ea5116046a6fae898bf20b5599f6328ab8f3f030b1a447b781d47853ef125f4693066d8ed5baa30439d8fe34f4474b4 : ℤ) + 5 = 0x888c1ca820ad9e7458614b83dc43a101cc11a7fdb0538607b81f650ee99ba735001a70d03a92afd3f0608e08dcd1ad943989d4e383286ff7b9d23ab087491f98d55aa2399d5a5ac366f9f7d2b4b454024e647783dddb18e76d23d4a79fac867eb02afb022ecf684bf946a782a0a727f73afc2d3163a475fad0f5bc663b0ec9479a8be5483b77d11d6e6c33b65388546b6114253e712d43df28b3969d1e9ee2839a0d34886440ac442e6026dba9dbbabae5ca604d896b2b69cc67dfcaa80f4fd1e3f6a2d9fa0edeac2459d219b25539bcc89aa5a586fa94b74f2b4af5dd361571a7a0c504f4a1b2d2d2040c0fedf3dd14d83e5c12b4d4ae34fc7b724bf3e98e4de2690426b84108f20e82f57c8d678d4cdf109f9ac585e2828c682d415da9cc1857d961eec7d1937e7201384f53409c60ad5b40330d446fcba33b3379b56951564c8384d5f7a17de6cd2f5c3c85a25c3d1f66b5544ec2b14c8131ac25773f503d97899cddd312739435631a2f33623f43ec37e67f28cfc6053d5c3e8a0e2bd272f10ea5116046a6fae898bf20b5599f6328ab8f3f030b1a447b781d47853ef125f4693066d8ed5baa30439d8fe34f4474b9 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0076 :
    betaHardy (catalogLo (75 : Fin 1000)) * betaHardy (catalogHi (75 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
