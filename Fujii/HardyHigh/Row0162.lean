import Fujii.HardyHigh.Row0162Part00
import Fujii.HardyHigh.Row0162Part01
import Fujii.HardyHigh.Row0162Part02
import Fujii.HardyHigh.Row0162Part03
import Fujii.HardyHigh.Row0162Part04
import Fujii.HardyHigh.Row0162Part05
import Fujii.HardyHigh.Row0162Part06
import Fujii.HardyHigh.Row0162Part07
import Fujii.HardyHigh.Row0162Part08
import Fujii.HardyHigh.Row0162Part09
import Fujii.HardyHigh.Row0162Part10
import Fujii.HardyHigh.Row0162Part11
import Fujii.HardyHigh.Row0162Part12
import Fujii.HardyHigh.Row0162Part13
import Fujii.HardyHigh.Row0162Part14
import Fujii.HardyHigh.Row0162Part15
import Fujii.HardyHigh.Row0162Part16
import Fujii.HardyHigh.Row0162Part17
import Fujii.HardyHigh.Row0162Part18
import Fujii.HardyHigh.Row0162Part19
import Fujii.HardyHigh.Row0162Part20
import Fujii.HardyHigh.Row0162Part21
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
  ⟨highNodesPart00, Row0162Part00.lo⟩,
  ⟨highNodesPart01, Row0162Part01.lo⟩,
  ⟨highNodesPart02, Row0162Part02.lo⟩,
  ⟨highNodesPart03, Row0162Part03.lo⟩,
  ⟨highNodesPart04, Row0162Part04.lo⟩,
  ⟨highNodesPart05, Row0162Part05.lo⟩,
  ⟨highNodesPart06, Row0162Part06.lo⟩,
  ⟨highNodesPart07, Row0162Part07.lo⟩,
  ⟨highNodesPart08, Row0162Part08.lo⟩,
  ⟨highNodesPart09, Row0162Part09.lo⟩,
  ⟨highNodesPart10, Row0162Part10.lo⟩,
  ⟨highNodesPart11, Row0162Part11.lo⟩,
  ⟨highNodesPart12, Row0162Part12.lo⟩,
  ⟨highNodesPart13, Row0162Part13.lo⟩,
  ⟨highNodesPart14, Row0162Part14.lo⟩,
  ⟨highNodesPart15, Row0162Part15.lo⟩,
  ⟨highNodesPart16, Row0162Part16.lo⟩,
  ⟨highNodesPart17, Row0162Part17.lo⟩,
  ⟨highNodesPart18, Row0162Part18.lo⟩,
  ⟨highNodesPart19, Row0162Part19.lo⟩,
  ⟨highNodesPart20, Row0162Part20.lo⟩,
  ⟨highNodesPart21, Row0162Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xf92f3bfac20079147e48214f26bbc5550e37bbaf97a1193720973169506ff54ae901705eae67e9421ddef67bf4fc23b3523b5e6d5833f2d90a7c303e3242029d2a12a03f69b19c1d3f02064bc750f7c8af7aa63d298d2e36e66f9236f0c3f2075c605603012ef4ad36a57504855ef05cd2f798371befc55894b0780516aa63e3c2e848b6f8bf60f19eea96c2e4d6caf33ddd7288521870d9acfe0cc10983a27a301d7d68fc4a8f277cf189b4ed1d70a8e535f0c9d2f433a394221006db652534513fde1d9a5b3738f9a03ab4f31cc0b6e3f43b02bc410ce2d9576c1c7d8a0273ea73e2904f746a2393f8b9c14301ddf20ecfe30a168ed68a97d1fd8f3d1998ba19be796c2d9d22d2bf5271255eb739148dd9ff2ecc99a5ee1bb0b934d107d473f805a618c706fd1a91dd07dd4e408bad58d0f5595b38985380e1d8e54a4e732fbf4ef45c495767676321dca09552657df724b0e37822e0cfec3c70bfd1fecb351cbcc08c98594620b30f1517af163c2fe649c6c418a0dadce35be92d11c317d079d8534071fcaa30b22d7b3d640d0b0e100b049b51531821bd9aa1f355ebed6eeb99dbfdb3691eabd2dba0cebf1a8dc25d (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0162Part00.lo_sum,
    Row0162Part01.lo_sum,
    Row0162Part02.lo_sum,
    Row0162Part03.lo_sum,
    Row0162Part04.lo_sum,
    Row0162Part05.lo_sum,
    Row0162Part06.lo_sum,
    Row0162Part07.lo_sum,
    Row0162Part08.lo_sum,
    Row0162Part09.lo_sum,
    Row0162Part10.lo_sum,
    Row0162Part11.lo_sum,
    Row0162Part12.lo_sum,
    Row0162Part13.lo_sum,
    Row0162Part14.lo_sum,
    Row0162Part15.lo_sum,
    Row0162Part16.lo_sum,
    Row0162Part17.lo_sum,
    Row0162Part18.lo_sum,
    Row0162Part19.lo_sum,
    Row0162Part20.lo_sum,
    Row0162Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0162Part00.hi⟩,
  ⟨highNodesPart01, Row0162Part01.hi⟩,
  ⟨highNodesPart02, Row0162Part02.hi⟩,
  ⟨highNodesPart03, Row0162Part03.hi⟩,
  ⟨highNodesPart04, Row0162Part04.hi⟩,
  ⟨highNodesPart05, Row0162Part05.hi⟩,
  ⟨highNodesPart06, Row0162Part06.hi⟩,
  ⟨highNodesPart07, Row0162Part07.hi⟩,
  ⟨highNodesPart08, Row0162Part08.hi⟩,
  ⟨highNodesPart09, Row0162Part09.hi⟩,
  ⟨highNodesPart10, Row0162Part10.hi⟩,
  ⟨highNodesPart11, Row0162Part11.hi⟩,
  ⟨highNodesPart12, Row0162Part12.hi⟩,
  ⟨highNodesPart13, Row0162Part13.hi⟩,
  ⟨highNodesPart14, Row0162Part14.hi⟩,
  ⟨highNodesPart15, Row0162Part15.hi⟩,
  ⟨highNodesPart16, Row0162Part16.hi⟩,
  ⟨highNodesPart17, Row0162Part17.hi⟩,
  ⟨highNodesPart18, Row0162Part18.hi⟩,
  ⟨highNodesPart19, Row0162Part19.hi⟩,
  ⟨highNodesPart20, Row0162Part20.hi⟩,
  ⟨highNodesPart21, Row0162Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xf92f3bfac20079147e48214f26bbc5550e37bbaf97a1193720973169506ff54ae901705eae67e9421ddef67bf4fc23b3523b5e6d5833f2d90a7c303e3242029d2a12a03f69b19c1d3f02064bc750f7c8af7aa63d298d2e36e66f9236f0c3f2075c605603012ef4ad36a57504855ef05cd2f798371befc55894b0780516aa63e3c2e848b6f8bf60f19eea96c2e4d6caf33ddd7288521870d9acfe0cc10983a27a301d7d68fc4a8f277cf189b4ed1d70a8e535f0c9d2f433a394221006db652534513fde1d9a5b3738f9a03ab4f31cc0b6e3f43b02bc410ce2d9576c1c7d8a0273ea73e2904f746a2393f8b9c14301ddf20ecfe30a168ed68a97d1fd8f3d1998ba19be796c2d9d22d2bf5271255eb739148dd9ff2ecc99a5ee1bb0b934d107d473f805a618c706fd1a91dd07dd4e408bad58d0f5595b38985380e1d8e54a4e732fbf4ef45c495767676321dca09552657df724b0e37822e0cfec3c70bfd1fecb351cbcc08c98594620b30f1517af163c2fe649c6c418a0dadce35be92d11c317d079d8534071fcaa30b22d7b3d640d0b0e100b049b51531821bd9aa1f355ebed6eeb99dbfdb3691eabd2dba0cebf1a8dc262 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0162Part00.hi_sum,
    Row0162Part01.hi_sum,
    Row0162Part02.hi_sum,
    Row0162Part03.hi_sum,
    Row0162Part04.hi_sum,
    Row0162Part05.hi_sum,
    Row0162Part06.hi_sum,
    Row0162Part07.hi_sum,
    Row0162Part08.hi_sum,
    Row0162Part09.hi_sum,
    Row0162Part10.hi_sum,
    Row0162Part11.hi_sum,
    Row0162Part12.hi_sum,
    Row0162Part13.hi_sum,
    Row0162Part14.hi_sum,
    Row0162Part15.hi_sum,
    Row0162Part16.hi_sum,
    Row0162Part17.hi_sum,
    Row0162Part18.hi_sum,
    Row0162Part19.hi_sum,
    Row0162Part20.hi_sum,
    Row0162Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (161 : Fin 1000) = true := by
  have hlo : (rowAt (161 : Fin 1000).val).lo = 0xf92f3bfac20079147e48214f26bbc5550e37bbaf97a1193720973169506ff54ae901705eae67e9421ddef67bf4fc23b3523b5e6d5833f2d90a7c303e3242029d2a12a03f69b19c1d3f02064bc750f7c8af7aa63d298d2e36e66f9236f0c3f2075c605603012ef4ad36a57504855ef05cd2f798371befc55894b0780516aa63e3c2e848b6f8bf60f19eea96c2e4d6caf33ddd7288521870d9acfe0cc10983a27a301d7d68fc4a8f277cf189b4ed1d70a8e535f0c9d2f433a394221006db652534513fde1d9a5b3738f9a03ab4f31cc0b6e3f43b02bc410ce2d9576c1c7d8a0273ea73e2904f746a2393f8b9c14301ddf20ecfe30a168ed68a97d1fd8f3d1998ba19be796c2d9d22d2bf5271255eb739148dd9ff2ecc99a5ee1bb0b934d107d473f805a618c706fd1a91dd07dd4e408bad58d0f5595b38985380e1d8e54a4e732fbf4ef45c495767676321dca09552657df724b0e37822e0cfec3c70bfd1fecb351cbcc08c98594620b30f1517af163c2fe649c6c418a0dadce35be92d11c317d079d8534071fcaa30b22d7b3d640d0b0e100b049b51531821bd9aa1f355ebed6eeb99dbfdb3691eabd2dba0cebf1a8dc25d := by decide +kernel
  have hden : bracketDen (focusAt (161 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xf92f3bfac20079147e48214f26bbc5550e37bbaf97a1193720973169506ff54ae901705eae67e9421ddef67bf4fc23b3523b5e6d5833f2d90a7c303e3242029d2a12a03f69b19c1d3f02064bc750f7c8af7aa63d298d2e36e66f9236f0c3f2075c605603012ef4ad36a57504855ef05cd2f798371befc55894b0780516aa63e3c2e848b6f8bf60f19eea96c2e4d6caf33ddd7288521870d9acfe0cc10983a27a301d7d68fc4a8f277cf189b4ed1d70a8e535f0c9d2f433a394221006db652534513fde1d9a5b3738f9a03ab4f31cc0b6e3f43b02bc410ce2d9576c1c7d8a0273ea73e2904f746a2393f8b9c14301ddf20ecfe30a168ed68a97d1fd8f3d1998ba19be796c2d9d22d2bf5271255eb739148dd9ff2ecc99a5ee1bb0b934d107d473f805a618c706fd1a91dd07dd4e408bad58d0f5595b38985380e1d8e54a4e732fbf4ef45c495767676321dca09552657df724b0e37822e0cfec3c70bfd1fecb351cbcc08c98594620b30f1517af163c2fe649c6c418a0dadce35be92d11c317d079d8534071fcaa30b22d7b3d640d0b0e100b049b51531821bd9aa1f355ebed6eeb99dbfdb3691eabd2dba0cebf1a8dc25d : ℤ) + 5 = 0xf92f3bfac20079147e48214f26bbc5550e37bbaf97a1193720973169506ff54ae901705eae67e9421ddef67bf4fc23b3523b5e6d5833f2d90a7c303e3242029d2a12a03f69b19c1d3f02064bc750f7c8af7aa63d298d2e36e66f9236f0c3f2075c605603012ef4ad36a57504855ef05cd2f798371befc55894b0780516aa63e3c2e848b6f8bf60f19eea96c2e4d6caf33ddd7288521870d9acfe0cc10983a27a301d7d68fc4a8f277cf189b4ed1d70a8e535f0c9d2f433a394221006db652534513fde1d9a5b3738f9a03ab4f31cc0b6e3f43b02bc410ce2d9576c1c7d8a0273ea73e2904f746a2393f8b9c14301ddf20ecfe30a168ed68a97d1fd8f3d1998ba19be796c2d9d22d2bf5271255eb739148dd9ff2ecc99a5ee1bb0b934d107d473f805a618c706fd1a91dd07dd4e408bad58d0f5595b38985380e1d8e54a4e732fbf4ef45c495767676321dca09552657df724b0e37822e0cfec3c70bfd1fecb351cbcc08c98594620b30f1517af163c2fe649c6c418a0dadce35be92d11c317d079d8534071fcaa30b22d7b3d640d0b0e100b049b51531821bd9aa1f355ebed6eeb99dbfdb3691eabd2dba0cebf1a8dc262 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0162 :
    betaHardy (catalogLo (161 : Fin 1000)) * betaHardy (catalogHi (161 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
