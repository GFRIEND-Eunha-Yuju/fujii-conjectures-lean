import Fujii.HardyHigh.Row0149Part00
import Fujii.HardyHigh.Row0149Part01
import Fujii.HardyHigh.Row0149Part02
import Fujii.HardyHigh.Row0149Part03
import Fujii.HardyHigh.Row0149Part04
import Fujii.HardyHigh.Row0149Part05
import Fujii.HardyHigh.Row0149Part06
import Fujii.HardyHigh.Row0149Part07
import Fujii.HardyHigh.Row0149Part08
import Fujii.HardyHigh.Row0149Part09
import Fujii.HardyHigh.Row0149Part10
import Fujii.HardyHigh.Row0149Part11
import Fujii.HardyHigh.Row0149Part12
import Fujii.HardyHigh.Row0149Part13
import Fujii.HardyHigh.Row0149Part14
import Fujii.HardyHigh.Row0149Part15
import Fujii.HardyHigh.Row0149Part16
import Fujii.HardyHigh.Row0149Part17
import Fujii.HardyHigh.Row0149Part18
import Fujii.HardyHigh.Row0149Part19
import Fujii.HardyHigh.Row0149Part20
import Fujii.HardyHigh.Row0149Part21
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
  ⟨highNodesPart00, Row0149Part00.lo⟩,
  ⟨highNodesPart01, Row0149Part01.lo⟩,
  ⟨highNodesPart02, Row0149Part02.lo⟩,
  ⟨highNodesPart03, Row0149Part03.lo⟩,
  ⟨highNodesPart04, Row0149Part04.lo⟩,
  ⟨highNodesPart05, Row0149Part05.lo⟩,
  ⟨highNodesPart06, Row0149Part06.lo⟩,
  ⟨highNodesPart07, Row0149Part07.lo⟩,
  ⟨highNodesPart08, Row0149Part08.lo⟩,
  ⟨highNodesPart09, Row0149Part09.lo⟩,
  ⟨highNodesPart10, Row0149Part10.lo⟩,
  ⟨highNodesPart11, Row0149Part11.lo⟩,
  ⟨highNodesPart12, Row0149Part12.lo⟩,
  ⟨highNodesPart13, Row0149Part13.lo⟩,
  ⟨highNodesPart14, Row0149Part14.lo⟩,
  ⟨highNodesPart15, Row0149Part15.lo⟩,
  ⟨highNodesPart16, Row0149Part16.lo⟩,
  ⟨highNodesPart17, Row0149Part17.lo⟩,
  ⟨highNodesPart18, Row0149Part18.lo⟩,
  ⟨highNodesPart19, Row0149Part19.lo⟩,
  ⟨highNodesPart20, Row0149Part20.lo⟩,
  ⟨highNodesPart21, Row0149Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xe90c4de7d62e7fc3c841456c07ddd77c1f03cacbdc97e0ca476c677306005b8e61719d525e523ad7e17314b05eb70c1e56de34a757cb535c635959bc686ed3120702f321204042d2df10e7693d63bcd901de47e318eac6f7fc38bf261fa5fcd577087ed884ab7d9588649b05b5173f2f19d0295fbfa9d224c8ff8ab9a1349844a5926fb873f004e930cc479b81e5dffdf6f81e7253bc76d6b4560d393fe2cf609b3a20a6a39bef9abed8a782408f20cd74c245eeecaab99a097113ae16e54ff06d5ac362ad78133c8a749cbb26c2ca39a0cb472606f0c21ae7d7681d3b2c703f165ddb0ad15b5c5403be9d73dbd015731e4d55e9ac763c66539f52bf10f53d0dd6c7beb928bf6e193adf1a089d29072afa4795e137be7637b95b0246d536c2ff3d93fc4f0cef176b1466e8bdf7d0e5507c418fe2e99463ba244a8794c24bbed5142c3b9b4236b351c90e113b776857e62099104b5ce61f1c6426bf8286ac869e73c525e1b2a0461e4bf72dca71bdc841d5b63be01beabc7592728883ad95a7f2d6834195981ef005dbedd4334b4161ac256badd1da1ae0b6dd632402de04d54ecea6da7c8ed32ba6df30e1b089841140df (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0149Part00.lo_sum,
    Row0149Part01.lo_sum,
    Row0149Part02.lo_sum,
    Row0149Part03.lo_sum,
    Row0149Part04.lo_sum,
    Row0149Part05.lo_sum,
    Row0149Part06.lo_sum,
    Row0149Part07.lo_sum,
    Row0149Part08.lo_sum,
    Row0149Part09.lo_sum,
    Row0149Part10.lo_sum,
    Row0149Part11.lo_sum,
    Row0149Part12.lo_sum,
    Row0149Part13.lo_sum,
    Row0149Part14.lo_sum,
    Row0149Part15.lo_sum,
    Row0149Part16.lo_sum,
    Row0149Part17.lo_sum,
    Row0149Part18.lo_sum,
    Row0149Part19.lo_sum,
    Row0149Part20.lo_sum,
    Row0149Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0149Part00.hi⟩,
  ⟨highNodesPart01, Row0149Part01.hi⟩,
  ⟨highNodesPart02, Row0149Part02.hi⟩,
  ⟨highNodesPart03, Row0149Part03.hi⟩,
  ⟨highNodesPart04, Row0149Part04.hi⟩,
  ⟨highNodesPart05, Row0149Part05.hi⟩,
  ⟨highNodesPart06, Row0149Part06.hi⟩,
  ⟨highNodesPart07, Row0149Part07.hi⟩,
  ⟨highNodesPart08, Row0149Part08.hi⟩,
  ⟨highNodesPart09, Row0149Part09.hi⟩,
  ⟨highNodesPart10, Row0149Part10.hi⟩,
  ⟨highNodesPart11, Row0149Part11.hi⟩,
  ⟨highNodesPart12, Row0149Part12.hi⟩,
  ⟨highNodesPart13, Row0149Part13.hi⟩,
  ⟨highNodesPart14, Row0149Part14.hi⟩,
  ⟨highNodesPart15, Row0149Part15.hi⟩,
  ⟨highNodesPart16, Row0149Part16.hi⟩,
  ⟨highNodesPart17, Row0149Part17.hi⟩,
  ⟨highNodesPart18, Row0149Part18.hi⟩,
  ⟨highNodesPart19, Row0149Part19.hi⟩,
  ⟨highNodesPart20, Row0149Part20.hi⟩,
  ⟨highNodesPart21, Row0149Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xe90c4de7d62e7fc3c841456c07ddd77c1f03cacbdc97e0ca476c677306005b8e61719d525e523ad7e17314b05eb70c1e56de34a757cb535c635959bc686ed3120702f321204042d2df10e7693d63bcd901de47e318eac6f7fc38bf261fa5fcd577087ed884ab7d9588649b05b5173f2f19d0295fbfa9d224c8ff8ab9a1349844a5926fb873f004e930cc479b81e5dffdf6f81e7253bc76d6b4560d393fe2cf609b3a20a6a39bef9abed8a782408f20cd74c245eeecaab99a097113ae16e54ff06d5ac362ad78133c8a749cbb26c2ca39a0cb472606f0c21ae7d7681d3b2c703f165ddb0ad15b5c5403be9d73dbd015731e4d55e9ac763c66539f52bf10f53d0dd6c7beb928bf6e193adf1a089d29072afa4795e137be7637b95b0246d536c2ff3d93fc4f0cef176b1466e8bdf7d0e5507c418fe2e99463ba244a8794c24bbed5142c3b9b4236b351c90e113b776857e62099104b5ce61f1c6426bf8286ac869e73c525e1b2a0461e4bf72dca71bdc841d5b63be01beabc7592728883ad95a7f2d6834195981ef005dbedd4334b4161ac256badd1da1ae0b6dd632402de04d54ecea6da7c8ed32ba6df30e1b089841140e4 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0149Part00.hi_sum,
    Row0149Part01.hi_sum,
    Row0149Part02.hi_sum,
    Row0149Part03.hi_sum,
    Row0149Part04.hi_sum,
    Row0149Part05.hi_sum,
    Row0149Part06.hi_sum,
    Row0149Part07.hi_sum,
    Row0149Part08.hi_sum,
    Row0149Part09.hi_sum,
    Row0149Part10.hi_sum,
    Row0149Part11.hi_sum,
    Row0149Part12.hi_sum,
    Row0149Part13.hi_sum,
    Row0149Part14.hi_sum,
    Row0149Part15.hi_sum,
    Row0149Part16.hi_sum,
    Row0149Part17.hi_sum,
    Row0149Part18.hi_sum,
    Row0149Part19.hi_sum,
    Row0149Part20.hi_sum,
    Row0149Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (148 : Fin 1000) = true := by
  have hlo : (rowAt (148 : Fin 1000).val).lo = 0xe90c4de7d62e7fc3c841456c07ddd77c1f03cacbdc97e0ca476c677306005b8e61719d525e523ad7e17314b05eb70c1e56de34a757cb535c635959bc686ed3120702f321204042d2df10e7693d63bcd901de47e318eac6f7fc38bf261fa5fcd577087ed884ab7d9588649b05b5173f2f19d0295fbfa9d224c8ff8ab9a1349844a5926fb873f004e930cc479b81e5dffdf6f81e7253bc76d6b4560d393fe2cf609b3a20a6a39bef9abed8a782408f20cd74c245eeecaab99a097113ae16e54ff06d5ac362ad78133c8a749cbb26c2ca39a0cb472606f0c21ae7d7681d3b2c703f165ddb0ad15b5c5403be9d73dbd015731e4d55e9ac763c66539f52bf10f53d0dd6c7beb928bf6e193adf1a089d29072afa4795e137be7637b95b0246d536c2ff3d93fc4f0cef176b1466e8bdf7d0e5507c418fe2e99463ba244a8794c24bbed5142c3b9b4236b351c90e113b776857e62099104b5ce61f1c6426bf8286ac869e73c525e1b2a0461e4bf72dca71bdc841d5b63be01beabc7592728883ad95a7f2d6834195981ef005dbedd4334b4161ac256badd1da1ae0b6dd632402de04d54ecea6da7c8ed32ba6df30e1b089841140df := by decide +kernel
  have hden : bracketDen (focusAt (148 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xe90c4de7d62e7fc3c841456c07ddd77c1f03cacbdc97e0ca476c677306005b8e61719d525e523ad7e17314b05eb70c1e56de34a757cb535c635959bc686ed3120702f321204042d2df10e7693d63bcd901de47e318eac6f7fc38bf261fa5fcd577087ed884ab7d9588649b05b5173f2f19d0295fbfa9d224c8ff8ab9a1349844a5926fb873f004e930cc479b81e5dffdf6f81e7253bc76d6b4560d393fe2cf609b3a20a6a39bef9abed8a782408f20cd74c245eeecaab99a097113ae16e54ff06d5ac362ad78133c8a749cbb26c2ca39a0cb472606f0c21ae7d7681d3b2c703f165ddb0ad15b5c5403be9d73dbd015731e4d55e9ac763c66539f52bf10f53d0dd6c7beb928bf6e193adf1a089d29072afa4795e137be7637b95b0246d536c2ff3d93fc4f0cef176b1466e8bdf7d0e5507c418fe2e99463ba244a8794c24bbed5142c3b9b4236b351c90e113b776857e62099104b5ce61f1c6426bf8286ac869e73c525e1b2a0461e4bf72dca71bdc841d5b63be01beabc7592728883ad95a7f2d6834195981ef005dbedd4334b4161ac256badd1da1ae0b6dd632402de04d54ecea6da7c8ed32ba6df30e1b089841140df : ℤ) + 5 = 0xe90c4de7d62e7fc3c841456c07ddd77c1f03cacbdc97e0ca476c677306005b8e61719d525e523ad7e17314b05eb70c1e56de34a757cb535c635959bc686ed3120702f321204042d2df10e7693d63bcd901de47e318eac6f7fc38bf261fa5fcd577087ed884ab7d9588649b05b5173f2f19d0295fbfa9d224c8ff8ab9a1349844a5926fb873f004e930cc479b81e5dffdf6f81e7253bc76d6b4560d393fe2cf609b3a20a6a39bef9abed8a782408f20cd74c245eeecaab99a097113ae16e54ff06d5ac362ad78133c8a749cbb26c2ca39a0cb472606f0c21ae7d7681d3b2c703f165ddb0ad15b5c5403be9d73dbd015731e4d55e9ac763c66539f52bf10f53d0dd6c7beb928bf6e193adf1a089d29072afa4795e137be7637b95b0246d536c2ff3d93fc4f0cef176b1466e8bdf7d0e5507c418fe2e99463ba244a8794c24bbed5142c3b9b4236b351c90e113b776857e62099104b5ce61f1c6426bf8286ac869e73c525e1b2a0461e4bf72dca71bdc841d5b63be01beabc7592728883ad95a7f2d6834195981ef005dbedd4334b4161ac256badd1da1ae0b6dd632402de04d54ecea6da7c8ed32ba6df30e1b089841140e4 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0149 :
    betaHardy (catalogLo (148 : Fin 1000)) * betaHardy (catalogHi (148 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
