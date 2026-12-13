import Fujii.HardyHigh.Row0145Part00
import Fujii.HardyHigh.Row0145Part01
import Fujii.HardyHigh.Row0145Part02
import Fujii.HardyHigh.Row0145Part03
import Fujii.HardyHigh.Row0145Part04
import Fujii.HardyHigh.Row0145Part05
import Fujii.HardyHigh.Row0145Part06
import Fujii.HardyHigh.Row0145Part07
import Fujii.HardyHigh.Row0145Part08
import Fujii.HardyHigh.Row0145Part09
import Fujii.HardyHigh.Row0145Part10
import Fujii.HardyHigh.Row0145Part11
import Fujii.HardyHigh.Row0145Part12
import Fujii.HardyHigh.Row0145Part13
import Fujii.HardyHigh.Row0145Part14
import Fujii.HardyHigh.Row0145Part15
import Fujii.HardyHigh.Row0145Part16
import Fujii.HardyHigh.Row0145Part17
import Fujii.HardyHigh.Row0145Part18
import Fujii.HardyHigh.Row0145Part19
import Fujii.HardyHigh.Row0145Part20
import Fujii.HardyHigh.Row0145Part21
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
  ⟨highNodesPart00, Row0145Part00.lo⟩,
  ⟨highNodesPart01, Row0145Part01.lo⟩,
  ⟨highNodesPart02, Row0145Part02.lo⟩,
  ⟨highNodesPart03, Row0145Part03.lo⟩,
  ⟨highNodesPart04, Row0145Part04.lo⟩,
  ⟨highNodesPart05, Row0145Part05.lo⟩,
  ⟨highNodesPart06, Row0145Part06.lo⟩,
  ⟨highNodesPart07, Row0145Part07.lo⟩,
  ⟨highNodesPart08, Row0145Part08.lo⟩,
  ⟨highNodesPart09, Row0145Part09.lo⟩,
  ⟨highNodesPart10, Row0145Part10.lo⟩,
  ⟨highNodesPart11, Row0145Part11.lo⟩,
  ⟨highNodesPart12, Row0145Part12.lo⟩,
  ⟨highNodesPart13, Row0145Part13.lo⟩,
  ⟨highNodesPart14, Row0145Part14.lo⟩,
  ⟨highNodesPart15, Row0145Part15.lo⟩,
  ⟨highNodesPart16, Row0145Part16.lo⟩,
  ⟨highNodesPart17, Row0145Part17.lo⟩,
  ⟨highNodesPart18, Row0145Part18.lo⟩,
  ⟨highNodesPart19, Row0145Part19.lo⟩,
  ⟨highNodesPart20, Row0145Part20.lo⟩,
  ⟨highNodesPart21, Row0145Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe467cf42bdcfb12ff7065e15c2710c68b80eb0a3c516ba3bef5d0acd95efdeeff7c649c52433acb001cddda555aaa887bb94015a6d972e81d3e6cd1b4e4f1184f69247adafd14be4d84a8083bebe6e7ca5fe3d486860746ec0422845b4a727d9d50c3908f43e0a14948cf3c478389a0d37af5b4f3d536a20443087584b4c96ec09b4e9bd097994e908f84e7e0c42f8778719a6ea885ee89530e08ce33cfb0ecacaefe3caf77e993aa0b09515e3a018511f2ab7113f84d3ab0da16716ca789ef231514cad906cf4044ca00d8befbe438ffb9e33d54af4308bf6ee93c434b3a74a13e635f693bb8ae95b52260004e8890e85d696a5566161d67c2c848118b6a0c7bfb3929dc00e3f1fad39eeeac1bdee420f64487d893ee8f7932a4a416031c17570709cc754347073693638e90bd5f6542307ceff051446bf10cf48237f9ba81fa1145781b9c874ad95adef19fd5a5f0cdb5711b2de3ab9fa05de38bf62cc2f7023fd2941f449213c89817f99e08f5bdfc0a6738baa9a8300e5ac60410602b9738559f4c2b79ae3cdb473fe3eee6cc08e10c780666a450fdf87211ebfed46a3839fe547107089c1d0674955110dc4d1515a (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0145Part00.lo_sum,
    Row0145Part01.lo_sum,
    Row0145Part02.lo_sum,
    Row0145Part03.lo_sum,
    Row0145Part04.lo_sum,
    Row0145Part05.lo_sum,
    Row0145Part06.lo_sum,
    Row0145Part07.lo_sum,
    Row0145Part08.lo_sum,
    Row0145Part09.lo_sum,
    Row0145Part10.lo_sum,
    Row0145Part11.lo_sum,
    Row0145Part12.lo_sum,
    Row0145Part13.lo_sum,
    Row0145Part14.lo_sum,
    Row0145Part15.lo_sum,
    Row0145Part16.lo_sum,
    Row0145Part17.lo_sum,
    Row0145Part18.lo_sum,
    Row0145Part19.lo_sum,
    Row0145Part20.lo_sum,
    Row0145Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0145Part00.hi⟩,
  ⟨highNodesPart01, Row0145Part01.hi⟩,
  ⟨highNodesPart02, Row0145Part02.hi⟩,
  ⟨highNodesPart03, Row0145Part03.hi⟩,
  ⟨highNodesPart04, Row0145Part04.hi⟩,
  ⟨highNodesPart05, Row0145Part05.hi⟩,
  ⟨highNodesPart06, Row0145Part06.hi⟩,
  ⟨highNodesPart07, Row0145Part07.hi⟩,
  ⟨highNodesPart08, Row0145Part08.hi⟩,
  ⟨highNodesPart09, Row0145Part09.hi⟩,
  ⟨highNodesPart10, Row0145Part10.hi⟩,
  ⟨highNodesPart11, Row0145Part11.hi⟩,
  ⟨highNodesPart12, Row0145Part12.hi⟩,
  ⟨highNodesPart13, Row0145Part13.hi⟩,
  ⟨highNodesPart14, Row0145Part14.hi⟩,
  ⟨highNodesPart15, Row0145Part15.hi⟩,
  ⟨highNodesPart16, Row0145Part16.hi⟩,
  ⟨highNodesPart17, Row0145Part17.hi⟩,
  ⟨highNodesPart18, Row0145Part18.hi⟩,
  ⟨highNodesPart19, Row0145Part19.hi⟩,
  ⟨highNodesPart20, Row0145Part20.hi⟩,
  ⟨highNodesPart21, Row0145Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe467cf42bdcfb12ff7065e15c2710c68b80eb0a3c516ba3bef5d0acd95efdeeff7c649c52433acb001cddda555aaa887bb94015a6d972e81d3e6cd1b4e4f1184f69247adafd14be4d84a8083bebe6e7ca5fe3d486860746ec0422845b4a727d9d50c3908f43e0a14948cf3c478389a0d37af5b4f3d536a20443087584b4c96ec09b4e9bd097994e908f84e7e0c42f8778719a6ea885ee89530e08ce33cfb0ecacaefe3caf77e993aa0b09515e3a018511f2ab7113f84d3ab0da16716ca789ef231514cad906cf4044ca00d8befbe438ffb9e33d54af4308bf6ee93c434b3a74a13e635f693bb8ae95b52260004e8890e85d696a5566161d67c2c848118b6a0c7bfb3929dc00e3f1fad39eeeac1bdee420f64487d893ee8f7932a4a416031c17570709cc754347073693638e90bd5f6542307ceff051446bf10cf48237f9ba81fa1145781b9c874ad95adef19fd5a5f0cdb5711b2de3ab9fa05de38bf62cc2f7023fd2941f449213c89817f99e08f5bdfc0a6738baa9a8300e5ac60410602b9738559f4c2b79ae3cdb473fe3eee6cc08e10c780666a450fdf87211ebfed46a3839fe547107089c1d0674955110dc4d1515f (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0145Part00.hi_sum,
    Row0145Part01.hi_sum,
    Row0145Part02.hi_sum,
    Row0145Part03.hi_sum,
    Row0145Part04.hi_sum,
    Row0145Part05.hi_sum,
    Row0145Part06.hi_sum,
    Row0145Part07.hi_sum,
    Row0145Part08.hi_sum,
    Row0145Part09.hi_sum,
    Row0145Part10.hi_sum,
    Row0145Part11.hi_sum,
    Row0145Part12.hi_sum,
    Row0145Part13.hi_sum,
    Row0145Part14.hi_sum,
    Row0145Part15.hi_sum,
    Row0145Part16.hi_sum,
    Row0145Part17.hi_sum,
    Row0145Part18.hi_sum,
    Row0145Part19.hi_sum,
    Row0145Part20.hi_sum,
    Row0145Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (144 : Fin 1000) = true := by
  have hlo : (rowAt (144 : Fin 1000).val).lo = 0xe467cf42bdcfb12ff7065e15c2710c68b80eb0a3c516ba3bef5d0acd95efdeeff7c649c52433acb001cddda555aaa887bb94015a6d972e81d3e6cd1b4e4f1184f69247adafd14be4d84a8083bebe6e7ca5fe3d486860746ec0422845b4a727d9d50c3908f43e0a14948cf3c478389a0d37af5b4f3d536a20443087584b4c96ec09b4e9bd097994e908f84e7e0c42f8778719a6ea885ee89530e08ce33cfb0ecacaefe3caf77e993aa0b09515e3a018511f2ab7113f84d3ab0da16716ca789ef231514cad906cf4044ca00d8befbe438ffb9e33d54af4308bf6ee93c434b3a74a13e635f693bb8ae95b52260004e8890e85d696a5566161d67c2c848118b6a0c7bfb3929dc00e3f1fad39eeeac1bdee420f64487d893ee8f7932a4a416031c17570709cc754347073693638e90bd5f6542307ceff051446bf10cf48237f9ba81fa1145781b9c874ad95adef19fd5a5f0cdb5711b2de3ab9fa05de38bf62cc2f7023fd2941f449213c89817f99e08f5bdfc0a6738baa9a8300e5ac60410602b9738559f4c2b79ae3cdb473fe3eee6cc08e10c780666a450fdf87211ebfed46a3839fe547107089c1d0674955110dc4d1515a := by decide +kernel
  have hden : bracketDen (focusAt (144 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe467cf42bdcfb12ff7065e15c2710c68b80eb0a3c516ba3bef5d0acd95efdeeff7c649c52433acb001cddda555aaa887bb94015a6d972e81d3e6cd1b4e4f1184f69247adafd14be4d84a8083bebe6e7ca5fe3d486860746ec0422845b4a727d9d50c3908f43e0a14948cf3c478389a0d37af5b4f3d536a20443087584b4c96ec09b4e9bd097994e908f84e7e0c42f8778719a6ea885ee89530e08ce33cfb0ecacaefe3caf77e993aa0b09515e3a018511f2ab7113f84d3ab0da16716ca789ef231514cad906cf4044ca00d8befbe438ffb9e33d54af4308bf6ee93c434b3a74a13e635f693bb8ae95b52260004e8890e85d696a5566161d67c2c848118b6a0c7bfb3929dc00e3f1fad39eeeac1bdee420f64487d893ee8f7932a4a416031c17570709cc754347073693638e90bd5f6542307ceff051446bf10cf48237f9ba81fa1145781b9c874ad95adef19fd5a5f0cdb5711b2de3ab9fa05de38bf62cc2f7023fd2941f449213c89817f99e08f5bdfc0a6738baa9a8300e5ac60410602b9738559f4c2b79ae3cdb473fe3eee6cc08e10c780666a450fdf87211ebfed46a3839fe547107089c1d0674955110dc4d1515a : ℤ) + 5 = 0xe467cf42bdcfb12ff7065e15c2710c68b80eb0a3c516ba3bef5d0acd95efdeeff7c649c52433acb001cddda555aaa887bb94015a6d972e81d3e6cd1b4e4f1184f69247adafd14be4d84a8083bebe6e7ca5fe3d486860746ec0422845b4a727d9d50c3908f43e0a14948cf3c478389a0d37af5b4f3d536a20443087584b4c96ec09b4e9bd097994e908f84e7e0c42f8778719a6ea885ee89530e08ce33cfb0ecacaefe3caf77e993aa0b09515e3a018511f2ab7113f84d3ab0da16716ca789ef231514cad906cf4044ca00d8befbe438ffb9e33d54af4308bf6ee93c434b3a74a13e635f693bb8ae95b52260004e8890e85d696a5566161d67c2c848118b6a0c7bfb3929dc00e3f1fad39eeeac1bdee420f64487d893ee8f7932a4a416031c17570709cc754347073693638e90bd5f6542307ceff051446bf10cf48237f9ba81fa1145781b9c874ad95adef19fd5a5f0cdb5711b2de3ab9fa05de38bf62cc2f7023fd2941f449213c89817f99e08f5bdfc0a6738baa9a8300e5ac60410602b9738559f4c2b79ae3cdb473fe3eee6cc08e10c780666a450fdf87211ebfed46a3839fe547107089c1d0674955110dc4d1515f by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0145 :
    betaHardy (catalogLo (144 : Fin 1000)) * betaHardy (catalogHi (144 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
