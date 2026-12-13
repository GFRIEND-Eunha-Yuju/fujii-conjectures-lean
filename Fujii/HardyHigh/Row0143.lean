import Fujii.HardyHigh.Row0143Part00
import Fujii.HardyHigh.Row0143Part01
import Fujii.HardyHigh.Row0143Part02
import Fujii.HardyHigh.Row0143Part03
import Fujii.HardyHigh.Row0143Part04
import Fujii.HardyHigh.Row0143Part05
import Fujii.HardyHigh.Row0143Part06
import Fujii.HardyHigh.Row0143Part07
import Fujii.HardyHigh.Row0143Part08
import Fujii.HardyHigh.Row0143Part09
import Fujii.HardyHigh.Row0143Part10
import Fujii.HardyHigh.Row0143Part11
import Fujii.HardyHigh.Row0143Part12
import Fujii.HardyHigh.Row0143Part13
import Fujii.HardyHigh.Row0143Part14
import Fujii.HardyHigh.Row0143Part15
import Fujii.HardyHigh.Row0143Part16
import Fujii.HardyHigh.Row0143Part17
import Fujii.HardyHigh.Row0143Part18
import Fujii.HardyHigh.Row0143Part19
import Fujii.HardyHigh.Row0143Part20
import Fujii.HardyHigh.Row0143Part21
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
  ⟨highNodesPart00, Row0143Part00.lo⟩,
  ⟨highNodesPart01, Row0143Part01.lo⟩,
  ⟨highNodesPart02, Row0143Part02.lo⟩,
  ⟨highNodesPart03, Row0143Part03.lo⟩,
  ⟨highNodesPart04, Row0143Part04.lo⟩,
  ⟨highNodesPart05, Row0143Part05.lo⟩,
  ⟨highNodesPart06, Row0143Part06.lo⟩,
  ⟨highNodesPart07, Row0143Part07.lo⟩,
  ⟨highNodesPart08, Row0143Part08.lo⟩,
  ⟨highNodesPart09, Row0143Part09.lo⟩,
  ⟨highNodesPart10, Row0143Part10.lo⟩,
  ⟨highNodesPart11, Row0143Part11.lo⟩,
  ⟨highNodesPart12, Row0143Part12.lo⟩,
  ⟨highNodesPart13, Row0143Part13.lo⟩,
  ⟨highNodesPart14, Row0143Part14.lo⟩,
  ⟨highNodesPart15, Row0143Part15.lo⟩,
  ⟨highNodesPart16, Row0143Part16.lo⟩,
  ⟨highNodesPart17, Row0143Part17.lo⟩,
  ⟨highNodesPart18, Row0143Part18.lo⟩,
  ⟨highNodesPart19, Row0143Part19.lo⟩,
  ⟨highNodesPart20, Row0143Part20.lo⟩,
  ⟨highNodesPart21, Row0143Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe14b132f1d2f08c8918b37e5ff04687a4f45725a14e773c949e69d08137804c7d4c2fab3b4d289b92306fbc3778b7894302b1180b0b2ef3d9d95e9c17ad79204f1645fefa45dd106f0929aa43124585525dcfb940c201b1001440084bf164270876c0168655fda95fbbb61a8b42b191cd396eb04b6057e48e9e83970df626836ddfc779baf1689fb88d4d65250d7e6a05d0622802e860e8a93dedbe039967a2f9a0e318ad3bed44c677669552ce90754e4f668f3fc9c6f6efed3e744be0f8e8abae2675a018da71fd434bf4d0654c69be47b424567d207bdd87b19ff3c0067eba6fed1885e1b35ff1dd6574ebf1f92753f093c75481e0ed3647439f7599f84cc7fdaf99e97527f476e4f919327d75d19b05f72441ce152aeea127af76a4a2dce0ac05ed398a178daf30951180b3565081fa73ff68c069978ac26971b5f6cf26b74f659286a091d0e1110f95f288356700b999364530818faf56f39d959eb8d1ef2d20766c7b8a62001662153d831ce3b469c8da4712ad38ab84b31e71c86f84549dae303d9283d42bdf7e93e97ae80989d8a1a8586c15bdb6384642f8fbd84da96d0b1a1de5eece6fce2fa578026653e3d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0143Part00.lo_sum,
    Row0143Part01.lo_sum,
    Row0143Part02.lo_sum,
    Row0143Part03.lo_sum,
    Row0143Part04.lo_sum,
    Row0143Part05.lo_sum,
    Row0143Part06.lo_sum,
    Row0143Part07.lo_sum,
    Row0143Part08.lo_sum,
    Row0143Part09.lo_sum,
    Row0143Part10.lo_sum,
    Row0143Part11.lo_sum,
    Row0143Part12.lo_sum,
    Row0143Part13.lo_sum,
    Row0143Part14.lo_sum,
    Row0143Part15.lo_sum,
    Row0143Part16.lo_sum,
    Row0143Part17.lo_sum,
    Row0143Part18.lo_sum,
    Row0143Part19.lo_sum,
    Row0143Part20.lo_sum,
    Row0143Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0143Part00.hi⟩,
  ⟨highNodesPart01, Row0143Part01.hi⟩,
  ⟨highNodesPart02, Row0143Part02.hi⟩,
  ⟨highNodesPart03, Row0143Part03.hi⟩,
  ⟨highNodesPart04, Row0143Part04.hi⟩,
  ⟨highNodesPart05, Row0143Part05.hi⟩,
  ⟨highNodesPart06, Row0143Part06.hi⟩,
  ⟨highNodesPart07, Row0143Part07.hi⟩,
  ⟨highNodesPart08, Row0143Part08.hi⟩,
  ⟨highNodesPart09, Row0143Part09.hi⟩,
  ⟨highNodesPart10, Row0143Part10.hi⟩,
  ⟨highNodesPart11, Row0143Part11.hi⟩,
  ⟨highNodesPart12, Row0143Part12.hi⟩,
  ⟨highNodesPart13, Row0143Part13.hi⟩,
  ⟨highNodesPart14, Row0143Part14.hi⟩,
  ⟨highNodesPart15, Row0143Part15.hi⟩,
  ⟨highNodesPart16, Row0143Part16.hi⟩,
  ⟨highNodesPart17, Row0143Part17.hi⟩,
  ⟨highNodesPart18, Row0143Part18.hi⟩,
  ⟨highNodesPart19, Row0143Part19.hi⟩,
  ⟨highNodesPart20, Row0143Part20.hi⟩,
  ⟨highNodesPart21, Row0143Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe14b132f1d2f08c8918b37e5ff04687a4f45725a14e773c949e69d08137804c7d4c2fab3b4d289b92306fbc3778b7894302b1180b0b2ef3d9d95e9c17ad79204f1645fefa45dd106f0929aa43124585525dcfb940c201b1001440084bf164270876c0168655fda95fbbb61a8b42b191cd396eb04b6057e48e9e83970df626836ddfc779baf1689fb88d4d65250d7e6a05d0622802e860e8a93dedbe039967a2f9a0e318ad3bed44c677669552ce90754e4f668f3fc9c6f6efed3e744be0f8e8abae2675a018da71fd434bf4d0654c69be47b424567d207bdd87b19ff3c0067eba6fed1885e1b35ff1dd6574ebf1f92753f093c75481e0ed3647439f7599f84cc7fdaf99e97527f476e4f919327d75d19b05f72441ce152aeea127af76a4a2dce0ac05ed398a178daf30951180b3565081fa73ff68c069978ac26971b5f6cf26b74f659286a091d0e1110f95f288356700b999364530818faf56f39d959eb8d1ef2d20766c7b8a62001662153d831ce3b469c8da4712ad38ab84b31e71c86f84549dae303d9283d42bdf7e93e97ae80989d8a1a8586c15bdb6384642f8fbd84da96d0b1a1de5eece6fce2fa578026653e42 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0143Part00.hi_sum,
    Row0143Part01.hi_sum,
    Row0143Part02.hi_sum,
    Row0143Part03.hi_sum,
    Row0143Part04.hi_sum,
    Row0143Part05.hi_sum,
    Row0143Part06.hi_sum,
    Row0143Part07.hi_sum,
    Row0143Part08.hi_sum,
    Row0143Part09.hi_sum,
    Row0143Part10.hi_sum,
    Row0143Part11.hi_sum,
    Row0143Part12.hi_sum,
    Row0143Part13.hi_sum,
    Row0143Part14.hi_sum,
    Row0143Part15.hi_sum,
    Row0143Part16.hi_sum,
    Row0143Part17.hi_sum,
    Row0143Part18.hi_sum,
    Row0143Part19.hi_sum,
    Row0143Part20.hi_sum,
    Row0143Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (142 : Fin 1000) = true := by
  have hlo : (rowAt (142 : Fin 1000).val).lo = 0xe14b132f1d2f08c8918b37e5ff04687a4f45725a14e773c949e69d08137804c7d4c2fab3b4d289b92306fbc3778b7894302b1180b0b2ef3d9d95e9c17ad79204f1645fefa45dd106f0929aa43124585525dcfb940c201b1001440084bf164270876c0168655fda95fbbb61a8b42b191cd396eb04b6057e48e9e83970df626836ddfc779baf1689fb88d4d65250d7e6a05d0622802e860e8a93dedbe039967a2f9a0e318ad3bed44c677669552ce90754e4f668f3fc9c6f6efed3e744be0f8e8abae2675a018da71fd434bf4d0654c69be47b424567d207bdd87b19ff3c0067eba6fed1885e1b35ff1dd6574ebf1f92753f093c75481e0ed3647439f7599f84cc7fdaf99e97527f476e4f919327d75d19b05f72441ce152aeea127af76a4a2dce0ac05ed398a178daf30951180b3565081fa73ff68c069978ac26971b5f6cf26b74f659286a091d0e1110f95f288356700b999364530818faf56f39d959eb8d1ef2d20766c7b8a62001662153d831ce3b469c8da4712ad38ab84b31e71c86f84549dae303d9283d42bdf7e93e97ae80989d8a1a8586c15bdb6384642f8fbd84da96d0b1a1de5eece6fce2fa578026653e3d := by decide +kernel
  have hden : bracketDen (focusAt (142 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe14b132f1d2f08c8918b37e5ff04687a4f45725a14e773c949e69d08137804c7d4c2fab3b4d289b92306fbc3778b7894302b1180b0b2ef3d9d95e9c17ad79204f1645fefa45dd106f0929aa43124585525dcfb940c201b1001440084bf164270876c0168655fda95fbbb61a8b42b191cd396eb04b6057e48e9e83970df626836ddfc779baf1689fb88d4d65250d7e6a05d0622802e860e8a93dedbe039967a2f9a0e318ad3bed44c677669552ce90754e4f668f3fc9c6f6efed3e744be0f8e8abae2675a018da71fd434bf4d0654c69be47b424567d207bdd87b19ff3c0067eba6fed1885e1b35ff1dd6574ebf1f92753f093c75481e0ed3647439f7599f84cc7fdaf99e97527f476e4f919327d75d19b05f72441ce152aeea127af76a4a2dce0ac05ed398a178daf30951180b3565081fa73ff68c069978ac26971b5f6cf26b74f659286a091d0e1110f95f288356700b999364530818faf56f39d959eb8d1ef2d20766c7b8a62001662153d831ce3b469c8da4712ad38ab84b31e71c86f84549dae303d9283d42bdf7e93e97ae80989d8a1a8586c15bdb6384642f8fbd84da96d0b1a1de5eece6fce2fa578026653e3d : ℤ) + 5 = 0xe14b132f1d2f08c8918b37e5ff04687a4f45725a14e773c949e69d08137804c7d4c2fab3b4d289b92306fbc3778b7894302b1180b0b2ef3d9d95e9c17ad79204f1645fefa45dd106f0929aa43124585525dcfb940c201b1001440084bf164270876c0168655fda95fbbb61a8b42b191cd396eb04b6057e48e9e83970df626836ddfc779baf1689fb88d4d65250d7e6a05d0622802e860e8a93dedbe039967a2f9a0e318ad3bed44c677669552ce90754e4f668f3fc9c6f6efed3e744be0f8e8abae2675a018da71fd434bf4d0654c69be47b424567d207bdd87b19ff3c0067eba6fed1885e1b35ff1dd6574ebf1f92753f093c75481e0ed3647439f7599f84cc7fdaf99e97527f476e4f919327d75d19b05f72441ce152aeea127af76a4a2dce0ac05ed398a178daf30951180b3565081fa73ff68c069978ac26971b5f6cf26b74f659286a091d0e1110f95f288356700b999364530818faf56f39d959eb8d1ef2d20766c7b8a62001662153d831ce3b469c8da4712ad38ab84b31e71c86f84549dae303d9283d42bdf7e93e97ae80989d8a1a8586c15bdb6384642f8fbd84da96d0b1a1de5eece6fce2fa578026653e42 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0143 :
    betaHardy (catalogLo (142 : Fin 1000)) * betaHardy (catalogHi (142 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
