import Fujii.HardyHigh.Row0065Part00
import Fujii.HardyHigh.Row0065Part01
import Fujii.HardyHigh.Row0065Part02
import Fujii.HardyHigh.Row0065Part03
import Fujii.HardyHigh.Row0065Part04
import Fujii.HardyHigh.Row0065Part05
import Fujii.HardyHigh.Row0065Part06
import Fujii.HardyHigh.Row0065Part07
import Fujii.HardyHigh.Row0065Part08
import Fujii.HardyHigh.Row0065Part09
import Fujii.HardyHigh.Row0065Part10
import Fujii.HardyHigh.Row0065Part11
import Fujii.HardyHigh.Row0065Part12
import Fujii.HardyHigh.Row0065Part13
import Fujii.HardyHigh.Row0065Part14
import Fujii.HardyHigh.Row0065Part15
import Fujii.HardyHigh.Row0065Part16
import Fujii.HardyHigh.Row0065Part17
import Fujii.HardyHigh.Row0065Part18
import Fujii.HardyHigh.Row0065Part19
import Fujii.HardyHigh.Row0065Part20
import Fujii.HardyHigh.Row0065Part21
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
  ⟨highNodesPart00, Row0065Part00.lo⟩,
  ⟨highNodesPart01, Row0065Part01.lo⟩,
  ⟨highNodesPart02, Row0065Part02.lo⟩,
  ⟨highNodesPart03, Row0065Part03.lo⟩,
  ⟨highNodesPart04, Row0065Part04.lo⟩,
  ⟨highNodesPart05, Row0065Part05.lo⟩,
  ⟨highNodesPart06, Row0065Part06.lo⟩,
  ⟨highNodesPart07, Row0065Part07.lo⟩,
  ⟨highNodesPart08, Row0065Part08.lo⟩,
  ⟨highNodesPart09, Row0065Part09.lo⟩,
  ⟨highNodesPart10, Row0065Part10.lo⟩,
  ⟨highNodesPart11, Row0065Part11.lo⟩,
  ⟨highNodesPart12, Row0065Part12.lo⟩,
  ⟨highNodesPart13, Row0065Part13.lo⟩,
  ⟨highNodesPart14, Row0065Part14.lo⟩,
  ⟨highNodesPart15, Row0065Part15.lo⟩,
  ⟨highNodesPart16, Row0065Part16.lo⟩,
  ⟨highNodesPart17, Row0065Part17.lo⟩,
  ⟨highNodesPart18, Row0065Part18.lo⟩,
  ⟨highNodesPart19, Row0065Part19.lo⟩,
  ⟨highNodesPart20, Row0065Part20.lo⟩,
  ⟨highNodesPart21, Row0065Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x78bb360effeb78f28a49d37cfcba5bf8ac265df604c46708ff1cc97169c51943760487e61dfd36920b7ba7e62653f60b2b2f9b9f7dea6cb45335454c8531732083f19421eb521682ea11be21e4eaacc4dfb90cb1b28665420f0f7a89fec7fd1d4e2f0d712e4cad57df0e89bbe0196c55cbfd72196f8bf4d84d7436402a971c0899f1febfd35e4729824f9ed63284836f0977f14bd76d9a4befe9467b16ec0f013ce1ad4d187b0297e03efb13f81ea50c40b177a2bbff08ffc6c8045c9ab635bf44803386f2ff57d1b25d0c5a4885db2089bf233da08a93d1e296d53b7d4cc8df373205b351bdb4d0348675c1b2c91cfbb0fa53417d69fd2302b8497261d9146432e18fb5769b2ee1fc58afa7e89baa331ad3e89016a4b68142136a396f2d72471057b231b9b5f295337a2d92fc18bbc38b7339226ad2c9d429269f74f357b43ba107903cc1dd51c99f8d0a89b862e978da6205136fd29b63c6494339c7732fbe1dabe851ea436b1332bf799fcebdbdd5b0ec48f93777121e528acd5b8d098124cad127a951580d118697f65b0b72a5995015fe12096c5b07680ec7508e100a5c17496b003769baee6e125b0269a8bc03da (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0065Part00.lo_sum,
    Row0065Part01.lo_sum,
    Row0065Part02.lo_sum,
    Row0065Part03.lo_sum,
    Row0065Part04.lo_sum,
    Row0065Part05.lo_sum,
    Row0065Part06.lo_sum,
    Row0065Part07.lo_sum,
    Row0065Part08.lo_sum,
    Row0065Part09.lo_sum,
    Row0065Part10.lo_sum,
    Row0065Part11.lo_sum,
    Row0065Part12.lo_sum,
    Row0065Part13.lo_sum,
    Row0065Part14.lo_sum,
    Row0065Part15.lo_sum,
    Row0065Part16.lo_sum,
    Row0065Part17.lo_sum,
    Row0065Part18.lo_sum,
    Row0065Part19.lo_sum,
    Row0065Part20.lo_sum,
    Row0065Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0065Part00.hi⟩,
  ⟨highNodesPart01, Row0065Part01.hi⟩,
  ⟨highNodesPart02, Row0065Part02.hi⟩,
  ⟨highNodesPart03, Row0065Part03.hi⟩,
  ⟨highNodesPart04, Row0065Part04.hi⟩,
  ⟨highNodesPart05, Row0065Part05.hi⟩,
  ⟨highNodesPart06, Row0065Part06.hi⟩,
  ⟨highNodesPart07, Row0065Part07.hi⟩,
  ⟨highNodesPart08, Row0065Part08.hi⟩,
  ⟨highNodesPart09, Row0065Part09.hi⟩,
  ⟨highNodesPart10, Row0065Part10.hi⟩,
  ⟨highNodesPart11, Row0065Part11.hi⟩,
  ⟨highNodesPart12, Row0065Part12.hi⟩,
  ⟨highNodesPart13, Row0065Part13.hi⟩,
  ⟨highNodesPart14, Row0065Part14.hi⟩,
  ⟨highNodesPart15, Row0065Part15.hi⟩,
  ⟨highNodesPart16, Row0065Part16.hi⟩,
  ⟨highNodesPart17, Row0065Part17.hi⟩,
  ⟨highNodesPart18, Row0065Part18.hi⟩,
  ⟨highNodesPart19, Row0065Part19.hi⟩,
  ⟨highNodesPart20, Row0065Part20.hi⟩,
  ⟨highNodesPart21, Row0065Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x78bb360effeb78f28a49d37cfcba5bf8ac265df604c46708ff1cc97169c51943760487e61dfd36920b7ba7e62653f60b2b2f9b9f7dea6cb45335454c8531732083f19421eb521682ea11be21e4eaacc4dfb90cb1b28665420f0f7a89fec7fd1d4e2f0d712e4cad57df0e89bbe0196c55cbfd72196f8bf4d84d7436402a971c0899f1febfd35e4729824f9ed63284836f0977f14bd76d9a4befe9467b16ec0f013ce1ad4d187b0297e03efb13f81ea50c40b177a2bbff08ffc6c8045c9ab635bf44803386f2ff57d1b25d0c5a4885db2089bf233da08a93d1e296d53b7d4cc8df373205b351bdb4d0348675c1b2c91cfbb0fa53417d69fd2302b8497261d9146432e18fb5769b2ee1fc58afa7e89baa331ad3e89016a4b68142136a396f2d72471057b231b9b5f295337a2d92fc18bbc38b7339226ad2c9d429269f74f357b43ba107903cc1dd51c99f8d0a89b862e978da6205136fd29b63c6494339c7732fbe1dabe851ea436b1332bf799fcebdbdd5b0ec48f93777121e528acd5b8d098124cad127a951580d118697f65b0b72a5995015fe12096c5b07680ec7508e100a5c17496b003769baee6e125b0269a8bc03df (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0065Part00.hi_sum,
    Row0065Part01.hi_sum,
    Row0065Part02.hi_sum,
    Row0065Part03.hi_sum,
    Row0065Part04.hi_sum,
    Row0065Part05.hi_sum,
    Row0065Part06.hi_sum,
    Row0065Part07.hi_sum,
    Row0065Part08.hi_sum,
    Row0065Part09.hi_sum,
    Row0065Part10.hi_sum,
    Row0065Part11.hi_sum,
    Row0065Part12.hi_sum,
    Row0065Part13.hi_sum,
    Row0065Part14.hi_sum,
    Row0065Part15.hi_sum,
    Row0065Part16.hi_sum,
    Row0065Part17.hi_sum,
    Row0065Part18.hi_sum,
    Row0065Part19.hi_sum,
    Row0065Part20.hi_sum,
    Row0065Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (64 : Fin 1000) = true := by
  have hlo : (rowAt (64 : Fin 1000).val).lo = 0x78bb360effeb78f28a49d37cfcba5bf8ac265df604c46708ff1cc97169c51943760487e61dfd36920b7ba7e62653f60b2b2f9b9f7dea6cb45335454c8531732083f19421eb521682ea11be21e4eaacc4dfb90cb1b28665420f0f7a89fec7fd1d4e2f0d712e4cad57df0e89bbe0196c55cbfd72196f8bf4d84d7436402a971c0899f1febfd35e4729824f9ed63284836f0977f14bd76d9a4befe9467b16ec0f013ce1ad4d187b0297e03efb13f81ea50c40b177a2bbff08ffc6c8045c9ab635bf44803386f2ff57d1b25d0c5a4885db2089bf233da08a93d1e296d53b7d4cc8df373205b351bdb4d0348675c1b2c91cfbb0fa53417d69fd2302b8497261d9146432e18fb5769b2ee1fc58afa7e89baa331ad3e89016a4b68142136a396f2d72471057b231b9b5f295337a2d92fc18bbc38b7339226ad2c9d429269f74f357b43ba107903cc1dd51c99f8d0a89b862e978da6205136fd29b63c6494339c7732fbe1dabe851ea436b1332bf799fcebdbdd5b0ec48f93777121e528acd5b8d098124cad127a951580d118697f65b0b72a5995015fe12096c5b07680ec7508e100a5c17496b003769baee6e125b0269a8bc03da := by decide +kernel
  have hden : bracketDen (focusAt (64 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x78bb360effeb78f28a49d37cfcba5bf8ac265df604c46708ff1cc97169c51943760487e61dfd36920b7ba7e62653f60b2b2f9b9f7dea6cb45335454c8531732083f19421eb521682ea11be21e4eaacc4dfb90cb1b28665420f0f7a89fec7fd1d4e2f0d712e4cad57df0e89bbe0196c55cbfd72196f8bf4d84d7436402a971c0899f1febfd35e4729824f9ed63284836f0977f14bd76d9a4befe9467b16ec0f013ce1ad4d187b0297e03efb13f81ea50c40b177a2bbff08ffc6c8045c9ab635bf44803386f2ff57d1b25d0c5a4885db2089bf233da08a93d1e296d53b7d4cc8df373205b351bdb4d0348675c1b2c91cfbb0fa53417d69fd2302b8497261d9146432e18fb5769b2ee1fc58afa7e89baa331ad3e89016a4b68142136a396f2d72471057b231b9b5f295337a2d92fc18bbc38b7339226ad2c9d429269f74f357b43ba107903cc1dd51c99f8d0a89b862e978da6205136fd29b63c6494339c7732fbe1dabe851ea436b1332bf799fcebdbdd5b0ec48f93777121e528acd5b8d098124cad127a951580d118697f65b0b72a5995015fe12096c5b07680ec7508e100a5c17496b003769baee6e125b0269a8bc03da : ℤ) + 5 = 0x78bb360effeb78f28a49d37cfcba5bf8ac265df604c46708ff1cc97169c51943760487e61dfd36920b7ba7e62653f60b2b2f9b9f7dea6cb45335454c8531732083f19421eb521682ea11be21e4eaacc4dfb90cb1b28665420f0f7a89fec7fd1d4e2f0d712e4cad57df0e89bbe0196c55cbfd72196f8bf4d84d7436402a971c0899f1febfd35e4729824f9ed63284836f0977f14bd76d9a4befe9467b16ec0f013ce1ad4d187b0297e03efb13f81ea50c40b177a2bbff08ffc6c8045c9ab635bf44803386f2ff57d1b25d0c5a4885db2089bf233da08a93d1e296d53b7d4cc8df373205b351bdb4d0348675c1b2c91cfbb0fa53417d69fd2302b8497261d9146432e18fb5769b2ee1fc58afa7e89baa331ad3e89016a4b68142136a396f2d72471057b231b9b5f295337a2d92fc18bbc38b7339226ad2c9d429269f74f357b43ba107903cc1dd51c99f8d0a89b862e978da6205136fd29b63c6494339c7732fbe1dabe851ea436b1332bf799fcebdbdd5b0ec48f93777121e528acd5b8d098124cad127a951580d118697f65b0b72a5995015fe12096c5b07680ec7508e100a5c17496b003769baee6e125b0269a8bc03df by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0065 :
    betaHardy (catalogLo (64 : Fin 1000)) * betaHardy (catalogHi (64 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
