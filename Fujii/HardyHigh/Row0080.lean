import Fujii.HardyHigh.Row0080Part00
import Fujii.HardyHigh.Row0080Part01
import Fujii.HardyHigh.Row0080Part02
import Fujii.HardyHigh.Row0080Part03
import Fujii.HardyHigh.Row0080Part04
import Fujii.HardyHigh.Row0080Part05
import Fujii.HardyHigh.Row0080Part06
import Fujii.HardyHigh.Row0080Part07
import Fujii.HardyHigh.Row0080Part08
import Fujii.HardyHigh.Row0080Part09
import Fujii.HardyHigh.Row0080Part10
import Fujii.HardyHigh.Row0080Part11
import Fujii.HardyHigh.Row0080Part12
import Fujii.HardyHigh.Row0080Part13
import Fujii.HardyHigh.Row0080Part14
import Fujii.HardyHigh.Row0080Part15
import Fujii.HardyHigh.Row0080Part16
import Fujii.HardyHigh.Row0080Part17
import Fujii.HardyHigh.Row0080Part18
import Fujii.HardyHigh.Row0080Part19
import Fujii.HardyHigh.Row0080Part20
import Fujii.HardyHigh.Row0080Part21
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
  ⟨highNodesPart00, Row0080Part00.lo⟩,
  ⟨highNodesPart01, Row0080Part01.lo⟩,
  ⟨highNodesPart02, Row0080Part02.lo⟩,
  ⟨highNodesPart03, Row0080Part03.lo⟩,
  ⟨highNodesPart04, Row0080Part04.lo⟩,
  ⟨highNodesPart05, Row0080Part05.lo⟩,
  ⟨highNodesPart06, Row0080Part06.lo⟩,
  ⟨highNodesPart07, Row0080Part07.lo⟩,
  ⟨highNodesPart08, Row0080Part08.lo⟩,
  ⟨highNodesPart09, Row0080Part09.lo⟩,
  ⟨highNodesPart10, Row0080Part10.lo⟩,
  ⟨highNodesPart11, Row0080Part11.lo⟩,
  ⟨highNodesPart12, Row0080Part12.lo⟩,
  ⟨highNodesPart13, Row0080Part13.lo⟩,
  ⟨highNodesPart14, Row0080Part14.lo⟩,
  ⟨highNodesPart15, Row0080Part15.lo⟩,
  ⟨highNodesPart16, Row0080Part16.lo⟩,
  ⟨highNodesPart17, Row0080Part17.lo⟩,
  ⟨highNodesPart18, Row0080Part18.lo⟩,
  ⟨highNodesPart19, Row0080Part19.lo⟩,
  ⟨highNodesPart20, Row0080Part20.lo⟩,
  ⟨highNodesPart21, Row0080Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x8e64f88bf6cf0f6b1807f09c2d39eebdc5bdb0491d156d13428eaa68e7c2f4921093286a3da6a3b569e9a784696118e51bb43149d68db758f637c7c80586ce4b852498652c59ad786dc9b94e74036547b5678a3026a007f6c48bd99987fb39f143dddc2972ecf33f18d9084e6a84113b6ad4531f57612c3f158b3d93abba464da075eaa27a8d490ffb711f7f46fdf158385c739274ff779d777b0b6c281d829f1284e2d3e32385b3dcffee20e26699a6f7ce7cb5f21f2bd321318044d69b6a761022adebc8316a6037287238d45aa0865b7e471b544c639f7e08ea41cd3e2a67d6e15d113ea3276e81ea0f42a9f5cacb9d3d859ccd3f20b45a3a26749174cf7c29b2de1ab43f90713853351c4759f0d76beb9c90d24aa537a37f75a3ea10bea4b91867abf0096b6f3a36bfcebf47680d5dc1f988d447edaca0e33f03ffd7f4b5e03e5841bf047f33c6483f9509d1116848115caefede35478c6c373571fe4108c4b7f74ea0210ff694aff198d954bb4d4d5d9668f4732f80098495fe99bef71d4e3268d327b4a59676dc2d663d9e3b7f1ebcca1db6837db028969b575a2d4462cc1cc0fec8b334dcd0461913fafd4630dd (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0080Part00.lo_sum,
    Row0080Part01.lo_sum,
    Row0080Part02.lo_sum,
    Row0080Part03.lo_sum,
    Row0080Part04.lo_sum,
    Row0080Part05.lo_sum,
    Row0080Part06.lo_sum,
    Row0080Part07.lo_sum,
    Row0080Part08.lo_sum,
    Row0080Part09.lo_sum,
    Row0080Part10.lo_sum,
    Row0080Part11.lo_sum,
    Row0080Part12.lo_sum,
    Row0080Part13.lo_sum,
    Row0080Part14.lo_sum,
    Row0080Part15.lo_sum,
    Row0080Part16.lo_sum,
    Row0080Part17.lo_sum,
    Row0080Part18.lo_sum,
    Row0080Part19.lo_sum,
    Row0080Part20.lo_sum,
    Row0080Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0080Part00.hi⟩,
  ⟨highNodesPart01, Row0080Part01.hi⟩,
  ⟨highNodesPart02, Row0080Part02.hi⟩,
  ⟨highNodesPart03, Row0080Part03.hi⟩,
  ⟨highNodesPart04, Row0080Part04.hi⟩,
  ⟨highNodesPart05, Row0080Part05.hi⟩,
  ⟨highNodesPart06, Row0080Part06.hi⟩,
  ⟨highNodesPart07, Row0080Part07.hi⟩,
  ⟨highNodesPart08, Row0080Part08.hi⟩,
  ⟨highNodesPart09, Row0080Part09.hi⟩,
  ⟨highNodesPart10, Row0080Part10.hi⟩,
  ⟨highNodesPart11, Row0080Part11.hi⟩,
  ⟨highNodesPart12, Row0080Part12.hi⟩,
  ⟨highNodesPart13, Row0080Part13.hi⟩,
  ⟨highNodesPart14, Row0080Part14.hi⟩,
  ⟨highNodesPart15, Row0080Part15.hi⟩,
  ⟨highNodesPart16, Row0080Part16.hi⟩,
  ⟨highNodesPart17, Row0080Part17.hi⟩,
  ⟨highNodesPart18, Row0080Part18.hi⟩,
  ⟨highNodesPart19, Row0080Part19.hi⟩,
  ⟨highNodesPart20, Row0080Part20.hi⟩,
  ⟨highNodesPart21, Row0080Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x8e64f88bf6cf0f6b1807f09c2d39eebdc5bdb0491d156d13428eaa68e7c2f4921093286a3da6a3b569e9a784696118e51bb43149d68db758f637c7c80586ce4b852498652c59ad786dc9b94e74036547b5678a3026a007f6c48bd99987fb39f143dddc2972ecf33f18d9084e6a84113b6ad4531f57612c3f158b3d93abba464da075eaa27a8d490ffb711f7f46fdf158385c739274ff779d777b0b6c281d829f1284e2d3e32385b3dcffee20e26699a6f7ce7cb5f21f2bd321318044d69b6a761022adebc8316a6037287238d45aa0865b7e471b544c639f7e08ea41cd3e2a67d6e15d113ea3276e81ea0f42a9f5cacb9d3d859ccd3f20b45a3a26749174cf7c29b2de1ab43f90713853351c4759f0d76beb9c90d24aa537a37f75a3ea10bea4b91867abf0096b6f3a36bfcebf47680d5dc1f988d447edaca0e33f03ffd7f4b5e03e5841bf047f33c6483f9509d1116848115caefede35478c6c373571fe4108c4b7f74ea0210ff694aff198d954bb4d4d5d9668f4732f80098495fe99bef71d4e3268d327b4a59676dc2d663d9e3b7f1ebcca1db6837db028969b575a2d4462cc1cc0fec8b334dcd0461913fafd4630e2 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0080Part00.hi_sum,
    Row0080Part01.hi_sum,
    Row0080Part02.hi_sum,
    Row0080Part03.hi_sum,
    Row0080Part04.hi_sum,
    Row0080Part05.hi_sum,
    Row0080Part06.hi_sum,
    Row0080Part07.hi_sum,
    Row0080Part08.hi_sum,
    Row0080Part09.hi_sum,
    Row0080Part10.hi_sum,
    Row0080Part11.hi_sum,
    Row0080Part12.hi_sum,
    Row0080Part13.hi_sum,
    Row0080Part14.hi_sum,
    Row0080Part15.hi_sum,
    Row0080Part16.hi_sum,
    Row0080Part17.hi_sum,
    Row0080Part18.hi_sum,
    Row0080Part19.hi_sum,
    Row0080Part20.hi_sum,
    Row0080Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (79 : Fin 1000) = true := by
  have hlo : (rowAt (79 : Fin 1000).val).lo = 0x8e64f88bf6cf0f6b1807f09c2d39eebdc5bdb0491d156d13428eaa68e7c2f4921093286a3da6a3b569e9a784696118e51bb43149d68db758f637c7c80586ce4b852498652c59ad786dc9b94e74036547b5678a3026a007f6c48bd99987fb39f143dddc2972ecf33f18d9084e6a84113b6ad4531f57612c3f158b3d93abba464da075eaa27a8d490ffb711f7f46fdf158385c739274ff779d777b0b6c281d829f1284e2d3e32385b3dcffee20e26699a6f7ce7cb5f21f2bd321318044d69b6a761022adebc8316a6037287238d45aa0865b7e471b544c639f7e08ea41cd3e2a67d6e15d113ea3276e81ea0f42a9f5cacb9d3d859ccd3f20b45a3a26749174cf7c29b2de1ab43f90713853351c4759f0d76beb9c90d24aa537a37f75a3ea10bea4b91867abf0096b6f3a36bfcebf47680d5dc1f988d447edaca0e33f03ffd7f4b5e03e5841bf047f33c6483f9509d1116848115caefede35478c6c373571fe4108c4b7f74ea0210ff694aff198d954bb4d4d5d9668f4732f80098495fe99bef71d4e3268d327b4a59676dc2d663d9e3b7f1ebcca1db6837db028969b575a2d4462cc1cc0fec8b334dcd0461913fafd4630dd := by decide +kernel
  have hden : bracketDen (focusAt (79 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x8e64f88bf6cf0f6b1807f09c2d39eebdc5bdb0491d156d13428eaa68e7c2f4921093286a3da6a3b569e9a784696118e51bb43149d68db758f637c7c80586ce4b852498652c59ad786dc9b94e74036547b5678a3026a007f6c48bd99987fb39f143dddc2972ecf33f18d9084e6a84113b6ad4531f57612c3f158b3d93abba464da075eaa27a8d490ffb711f7f46fdf158385c739274ff779d777b0b6c281d829f1284e2d3e32385b3dcffee20e26699a6f7ce7cb5f21f2bd321318044d69b6a761022adebc8316a6037287238d45aa0865b7e471b544c639f7e08ea41cd3e2a67d6e15d113ea3276e81ea0f42a9f5cacb9d3d859ccd3f20b45a3a26749174cf7c29b2de1ab43f90713853351c4759f0d76beb9c90d24aa537a37f75a3ea10bea4b91867abf0096b6f3a36bfcebf47680d5dc1f988d447edaca0e33f03ffd7f4b5e03e5841bf047f33c6483f9509d1116848115caefede35478c6c373571fe4108c4b7f74ea0210ff694aff198d954bb4d4d5d9668f4732f80098495fe99bef71d4e3268d327b4a59676dc2d663d9e3b7f1ebcca1db6837db028969b575a2d4462cc1cc0fec8b334dcd0461913fafd4630dd : ℤ) + 5 = 0x8e64f88bf6cf0f6b1807f09c2d39eebdc5bdb0491d156d13428eaa68e7c2f4921093286a3da6a3b569e9a784696118e51bb43149d68db758f637c7c80586ce4b852498652c59ad786dc9b94e74036547b5678a3026a007f6c48bd99987fb39f143dddc2972ecf33f18d9084e6a84113b6ad4531f57612c3f158b3d93abba464da075eaa27a8d490ffb711f7f46fdf158385c739274ff779d777b0b6c281d829f1284e2d3e32385b3dcffee20e26699a6f7ce7cb5f21f2bd321318044d69b6a761022adebc8316a6037287238d45aa0865b7e471b544c639f7e08ea41cd3e2a67d6e15d113ea3276e81ea0f42a9f5cacb9d3d859ccd3f20b45a3a26749174cf7c29b2de1ab43f90713853351c4759f0d76beb9c90d24aa537a37f75a3ea10bea4b91867abf0096b6f3a36bfcebf47680d5dc1f988d447edaca0e33f03ffd7f4b5e03e5841bf047f33c6483f9509d1116848115caefede35478c6c373571fe4108c4b7f74ea0210ff694aff198d954bb4d4d5d9668f4732f80098495fe99bef71d4e3268d327b4a59676dc2d663d9e3b7f1ebcca1db6837db028969b575a2d4462cc1cc0fec8b334dcd0461913fafd4630e2 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0080 :
    betaHardy (catalogLo (79 : Fin 1000)) * betaHardy (catalogHi (79 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
