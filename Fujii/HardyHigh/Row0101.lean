import Fujii.HardyHigh.Row0101Part00
import Fujii.HardyHigh.Row0101Part01
import Fujii.HardyHigh.Row0101Part02
import Fujii.HardyHigh.Row0101Part03
import Fujii.HardyHigh.Row0101Part04
import Fujii.HardyHigh.Row0101Part05
import Fujii.HardyHigh.Row0101Part06
import Fujii.HardyHigh.Row0101Part07
import Fujii.HardyHigh.Row0101Part08
import Fujii.HardyHigh.Row0101Part09
import Fujii.HardyHigh.Row0101Part10
import Fujii.HardyHigh.Row0101Part11
import Fujii.HardyHigh.Row0101Part12
import Fujii.HardyHigh.Row0101Part13
import Fujii.HardyHigh.Row0101Part14
import Fujii.HardyHigh.Row0101Part15
import Fujii.HardyHigh.Row0101Part16
import Fujii.HardyHigh.Row0101Part17
import Fujii.HardyHigh.Row0101Part18
import Fujii.HardyHigh.Row0101Part19
import Fujii.HardyHigh.Row0101Part20
import Fujii.HardyHigh.Row0101Part21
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
  ⟨highNodesPart00, Row0101Part00.lo⟩,
  ⟨highNodesPart01, Row0101Part01.lo⟩,
  ⟨highNodesPart02, Row0101Part02.lo⟩,
  ⟨highNodesPart03, Row0101Part03.lo⟩,
  ⟨highNodesPart04, Row0101Part04.lo⟩,
  ⟨highNodesPart05, Row0101Part05.lo⟩,
  ⟨highNodesPart06, Row0101Part06.lo⟩,
  ⟨highNodesPart07, Row0101Part07.lo⟩,
  ⟨highNodesPart08, Row0101Part08.lo⟩,
  ⟨highNodesPart09, Row0101Part09.lo⟩,
  ⟨highNodesPart10, Row0101Part10.lo⟩,
  ⟨highNodesPart11, Row0101Part11.lo⟩,
  ⟨highNodesPart12, Row0101Part12.lo⟩,
  ⟨highNodesPart13, Row0101Part13.lo⟩,
  ⟨highNodesPart14, Row0101Part14.lo⟩,
  ⟨highNodesPart15, Row0101Part15.lo⟩,
  ⟨highNodesPart16, Row0101Part16.lo⟩,
  ⟨highNodesPart17, Row0101Part17.lo⟩,
  ⟨highNodesPart18, Row0101Part18.lo⟩,
  ⟨highNodesPart19, Row0101Part19.lo⟩,
  ⟨highNodesPart20, Row0101Part20.lo⟩,
  ⟨highNodesPart21, Row0101Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xaabc19b093e56bf821aea8eda492a09d699320852a79de3cd1596546217c25e1d7630e66e7121a25deaa026f48e1f93c37cbb42bd0a6f5106ebc42c6bedb8e33a15623fe77981d4ba19680d251ace035a19f959ae806ceff8d08d5ce0fba903715b10c725e593ab8dafb0f107e8c7fa37061097f5a7296b4a8435c9e507f2a8a430a6c0d672906251b3c486ea753b6a7f141911d6918f7da07c45444cf493406cab07304d125be49160929ea94c2468849175954065126a21eb870fa109e840d23d8c6411b5f06a350fb809e5696dba4cf790aa65c3b6f5305a6d1921b48a6481730c499352e04c0bb30ec5305830576149c5cc6164804e0539bfd6fa7f6c0096ce24dd316879ab70393ab750c10888e0a9c3ac1f1a13b58b5ec78b921a3b5f1de1d6e5fbc781daa52b4e638f1d53d0af7545655eb774847cb58143186757e8f2d9e3a20ff47233203afcbd41b98d8625a2d49ee1153da774951f106aae09ffd84091106838edc72f1cfa0d8b915ea480d8c8a4308657915c59650bf4ab0890ab5bbfd042dc56e8cc3e2f269fbac2c8c03038c72968dab44d6840a2ffaec835972e33d8878c039df22374d8c1305512206 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0101Part00.lo_sum,
    Row0101Part01.lo_sum,
    Row0101Part02.lo_sum,
    Row0101Part03.lo_sum,
    Row0101Part04.lo_sum,
    Row0101Part05.lo_sum,
    Row0101Part06.lo_sum,
    Row0101Part07.lo_sum,
    Row0101Part08.lo_sum,
    Row0101Part09.lo_sum,
    Row0101Part10.lo_sum,
    Row0101Part11.lo_sum,
    Row0101Part12.lo_sum,
    Row0101Part13.lo_sum,
    Row0101Part14.lo_sum,
    Row0101Part15.lo_sum,
    Row0101Part16.lo_sum,
    Row0101Part17.lo_sum,
    Row0101Part18.lo_sum,
    Row0101Part19.lo_sum,
    Row0101Part20.lo_sum,
    Row0101Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0101Part00.hi⟩,
  ⟨highNodesPart01, Row0101Part01.hi⟩,
  ⟨highNodesPart02, Row0101Part02.hi⟩,
  ⟨highNodesPart03, Row0101Part03.hi⟩,
  ⟨highNodesPart04, Row0101Part04.hi⟩,
  ⟨highNodesPart05, Row0101Part05.hi⟩,
  ⟨highNodesPart06, Row0101Part06.hi⟩,
  ⟨highNodesPart07, Row0101Part07.hi⟩,
  ⟨highNodesPart08, Row0101Part08.hi⟩,
  ⟨highNodesPart09, Row0101Part09.hi⟩,
  ⟨highNodesPart10, Row0101Part10.hi⟩,
  ⟨highNodesPart11, Row0101Part11.hi⟩,
  ⟨highNodesPart12, Row0101Part12.hi⟩,
  ⟨highNodesPart13, Row0101Part13.hi⟩,
  ⟨highNodesPart14, Row0101Part14.hi⟩,
  ⟨highNodesPart15, Row0101Part15.hi⟩,
  ⟨highNodesPart16, Row0101Part16.hi⟩,
  ⟨highNodesPart17, Row0101Part17.hi⟩,
  ⟨highNodesPart18, Row0101Part18.hi⟩,
  ⟨highNodesPart19, Row0101Part19.hi⟩,
  ⟨highNodesPart20, Row0101Part20.hi⟩,
  ⟨highNodesPart21, Row0101Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xaabc19b093e56bf821aea8eda492a09d699320852a79de3cd1596546217c25e1d7630e66e7121a25deaa026f48e1f93c37cbb42bd0a6f5106ebc42c6bedb8e33a15623fe77981d4ba19680d251ace035a19f959ae806ceff8d08d5ce0fba903715b10c725e593ab8dafb0f107e8c7fa37061097f5a7296b4a8435c9e507f2a8a430a6c0d672906251b3c486ea753b6a7f141911d6918f7da07c45444cf493406cab07304d125be49160929ea94c2468849175954065126a21eb870fa109e840d23d8c6411b5f06a350fb809e5696dba4cf790aa65c3b6f5305a6d1921b48a6481730c499352e04c0bb30ec5305830576149c5cc6164804e0539bfd6fa7f6c0096ce24dd316879ab70393ab750c10888e0a9c3ac1f1a13b58b5ec78b921a3b5f1de1d6e5fbc781daa52b4e638f1d53d0af7545655eb774847cb58143186757e8f2d9e3a20ff47233203afcbd41b98d8625a2d49ee1153da774951f106aae09ffd84091106838edc72f1cfa0d8b915ea480d8c8a4308657915c59650bf4ab0890ab5bbfd042dc56e8cc3e2f269fbac2c8c03038c72968dab44d6840a2ffaec835972e33d8878c039df22374d8c130551220b (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0101Part00.hi_sum,
    Row0101Part01.hi_sum,
    Row0101Part02.hi_sum,
    Row0101Part03.hi_sum,
    Row0101Part04.hi_sum,
    Row0101Part05.hi_sum,
    Row0101Part06.hi_sum,
    Row0101Part07.hi_sum,
    Row0101Part08.hi_sum,
    Row0101Part09.hi_sum,
    Row0101Part10.hi_sum,
    Row0101Part11.hi_sum,
    Row0101Part12.hi_sum,
    Row0101Part13.hi_sum,
    Row0101Part14.hi_sum,
    Row0101Part15.hi_sum,
    Row0101Part16.hi_sum,
    Row0101Part17.hi_sum,
    Row0101Part18.hi_sum,
    Row0101Part19.hi_sum,
    Row0101Part20.hi_sum,
    Row0101Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (100 : Fin 1000) = true := by
  have hlo : (rowAt (100 : Fin 1000).val).lo = 0xaabc19b093e56bf821aea8eda492a09d699320852a79de3cd1596546217c25e1d7630e66e7121a25deaa026f48e1f93c37cbb42bd0a6f5106ebc42c6bedb8e33a15623fe77981d4ba19680d251ace035a19f959ae806ceff8d08d5ce0fba903715b10c725e593ab8dafb0f107e8c7fa37061097f5a7296b4a8435c9e507f2a8a430a6c0d672906251b3c486ea753b6a7f141911d6918f7da07c45444cf493406cab07304d125be49160929ea94c2468849175954065126a21eb870fa109e840d23d8c6411b5f06a350fb809e5696dba4cf790aa65c3b6f5305a6d1921b48a6481730c499352e04c0bb30ec5305830576149c5cc6164804e0539bfd6fa7f6c0096ce24dd316879ab70393ab750c10888e0a9c3ac1f1a13b58b5ec78b921a3b5f1de1d6e5fbc781daa52b4e638f1d53d0af7545655eb774847cb58143186757e8f2d9e3a20ff47233203afcbd41b98d8625a2d49ee1153da774951f106aae09ffd84091106838edc72f1cfa0d8b915ea480d8c8a4308657915c59650bf4ab0890ab5bbfd042dc56e8cc3e2f269fbac2c8c03038c72968dab44d6840a2ffaec835972e33d8878c039df22374d8c1305512206 := by decide +kernel
  have hden : bracketDen (focusAt (100 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xaabc19b093e56bf821aea8eda492a09d699320852a79de3cd1596546217c25e1d7630e66e7121a25deaa026f48e1f93c37cbb42bd0a6f5106ebc42c6bedb8e33a15623fe77981d4ba19680d251ace035a19f959ae806ceff8d08d5ce0fba903715b10c725e593ab8dafb0f107e8c7fa37061097f5a7296b4a8435c9e507f2a8a430a6c0d672906251b3c486ea753b6a7f141911d6918f7da07c45444cf493406cab07304d125be49160929ea94c2468849175954065126a21eb870fa109e840d23d8c6411b5f06a350fb809e5696dba4cf790aa65c3b6f5305a6d1921b48a6481730c499352e04c0bb30ec5305830576149c5cc6164804e0539bfd6fa7f6c0096ce24dd316879ab70393ab750c10888e0a9c3ac1f1a13b58b5ec78b921a3b5f1de1d6e5fbc781daa52b4e638f1d53d0af7545655eb774847cb58143186757e8f2d9e3a20ff47233203afcbd41b98d8625a2d49ee1153da774951f106aae09ffd84091106838edc72f1cfa0d8b915ea480d8c8a4308657915c59650bf4ab0890ab5bbfd042dc56e8cc3e2f269fbac2c8c03038c72968dab44d6840a2ffaec835972e33d8878c039df22374d8c1305512206 : ℤ) + 5 = 0xaabc19b093e56bf821aea8eda492a09d699320852a79de3cd1596546217c25e1d7630e66e7121a25deaa026f48e1f93c37cbb42bd0a6f5106ebc42c6bedb8e33a15623fe77981d4ba19680d251ace035a19f959ae806ceff8d08d5ce0fba903715b10c725e593ab8dafb0f107e8c7fa37061097f5a7296b4a8435c9e507f2a8a430a6c0d672906251b3c486ea753b6a7f141911d6918f7da07c45444cf493406cab07304d125be49160929ea94c2468849175954065126a21eb870fa109e840d23d8c6411b5f06a350fb809e5696dba4cf790aa65c3b6f5305a6d1921b48a6481730c499352e04c0bb30ec5305830576149c5cc6164804e0539bfd6fa7f6c0096ce24dd316879ab70393ab750c10888e0a9c3ac1f1a13b58b5ec78b921a3b5f1de1d6e5fbc781daa52b4e638f1d53d0af7545655eb774847cb58143186757e8f2d9e3a20ff47233203afcbd41b98d8625a2d49ee1153da774951f106aae09ffd84091106838edc72f1cfa0d8b915ea480d8c8a4308657915c59650bf4ab0890ab5bbfd042dc56e8cc3e2f269fbac2c8c03038c72968dab44d6840a2ffaec835972e33d8878c039df22374d8c130551220b by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0101 :
    betaHardy (catalogLo (100 : Fin 1000)) * betaHardy (catalogHi (100 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
