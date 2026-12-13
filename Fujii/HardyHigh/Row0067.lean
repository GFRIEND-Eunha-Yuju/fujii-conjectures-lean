import Fujii.HardyHigh.Row0067Part00
import Fujii.HardyHigh.Row0067Part01
import Fujii.HardyHigh.Row0067Part02
import Fujii.HardyHigh.Row0067Part03
import Fujii.HardyHigh.Row0067Part04
import Fujii.HardyHigh.Row0067Part05
import Fujii.HardyHigh.Row0067Part06
import Fujii.HardyHigh.Row0067Part07
import Fujii.HardyHigh.Row0067Part08
import Fujii.HardyHigh.Row0067Part09
import Fujii.HardyHigh.Row0067Part10
import Fujii.HardyHigh.Row0067Part11
import Fujii.HardyHigh.Row0067Part12
import Fujii.HardyHigh.Row0067Part13
import Fujii.HardyHigh.Row0067Part14
import Fujii.HardyHigh.Row0067Part15
import Fujii.HardyHigh.Row0067Part16
import Fujii.HardyHigh.Row0067Part17
import Fujii.HardyHigh.Row0067Part18
import Fujii.HardyHigh.Row0067Part19
import Fujii.HardyHigh.Row0067Part20
import Fujii.HardyHigh.Row0067Part21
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
  ⟨highNodesPart00, Row0067Part00.lo⟩,
  ⟨highNodesPart01, Row0067Part01.lo⟩,
  ⟨highNodesPart02, Row0067Part02.lo⟩,
  ⟨highNodesPart03, Row0067Part03.lo⟩,
  ⟨highNodesPart04, Row0067Part04.lo⟩,
  ⟨highNodesPart05, Row0067Part05.lo⟩,
  ⟨highNodesPart06, Row0067Part06.lo⟩,
  ⟨highNodesPart07, Row0067Part07.lo⟩,
  ⟨highNodesPart08, Row0067Part08.lo⟩,
  ⟨highNodesPart09, Row0067Part09.lo⟩,
  ⟨highNodesPart10, Row0067Part10.lo⟩,
  ⟨highNodesPart11, Row0067Part11.lo⟩,
  ⟨highNodesPart12, Row0067Part12.lo⟩,
  ⟨highNodesPart13, Row0067Part13.lo⟩,
  ⟨highNodesPart14, Row0067Part14.lo⟩,
  ⟨highNodesPart15, Row0067Part15.lo⟩,
  ⟨highNodesPart16, Row0067Part16.lo⟩,
  ⟨highNodesPart17, Row0067Part17.lo⟩,
  ⟨highNodesPart18, Row0067Part18.lo⟩,
  ⟨highNodesPart19, Row0067Part19.lo⟩,
  ⟨highNodesPart20, Row0067Part20.lo⟩,
  ⟨highNodesPart21, Row0067Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x7bcb678c2ca64d934716665116e324eb7502459c635fbaae77375dc1ea2f3480c2dc40ea904c398b198540ff929732633ec68a8ec1d9286822b90418de877df1636b798ea4e1e8548d4bee22ca8a2efe2a8fc86a590da028d9c6c5126cfa005844cb6c2ad1829bff4fad68fb0886686f33e686c16826af1d2aa73c670a1d1914f5bb5c7aefc494e38a9c24fa9cb30db8db32926201aee6d4e183e6f441020a73377e570630e7a9d68368b0eaae6401f490c5d4cbe4bae9a455f42d261115800424b8a74c3efdd0dba3e41855519c0656608a4aabbb62d25b6e6670582828598fc3b3bb8ec1c14d1b35aa1ff82a49f4232857a8bc39d3a52663a0986cacbd72141671e640dc4ad988147f4532d49e62672dea4741b24a51d1db4dafe82bc33d6b3799c06c0e02697326bcd61c0b2c4da9815e9fa87b67af68455dcc14839d8851c47c8a5ef7eed8b4a8ff4367f5da056c37cd8311f3aa31cd5d63036c705584d4b977a1c82fdc90737da542dee31e0cbfbd86f4c0476c5efbe1cbe50633be8957f61f0f8ce129f2eb9984e86f5c9060377dcfb408342a8334b5623649e3902b7066828fce23858f4c691288816db5f8e844 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0067Part00.lo_sum,
    Row0067Part01.lo_sum,
    Row0067Part02.lo_sum,
    Row0067Part03.lo_sum,
    Row0067Part04.lo_sum,
    Row0067Part05.lo_sum,
    Row0067Part06.lo_sum,
    Row0067Part07.lo_sum,
    Row0067Part08.lo_sum,
    Row0067Part09.lo_sum,
    Row0067Part10.lo_sum,
    Row0067Part11.lo_sum,
    Row0067Part12.lo_sum,
    Row0067Part13.lo_sum,
    Row0067Part14.lo_sum,
    Row0067Part15.lo_sum,
    Row0067Part16.lo_sum,
    Row0067Part17.lo_sum,
    Row0067Part18.lo_sum,
    Row0067Part19.lo_sum,
    Row0067Part20.lo_sum,
    Row0067Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0067Part00.hi⟩,
  ⟨highNodesPart01, Row0067Part01.hi⟩,
  ⟨highNodesPart02, Row0067Part02.hi⟩,
  ⟨highNodesPart03, Row0067Part03.hi⟩,
  ⟨highNodesPart04, Row0067Part04.hi⟩,
  ⟨highNodesPart05, Row0067Part05.hi⟩,
  ⟨highNodesPart06, Row0067Part06.hi⟩,
  ⟨highNodesPart07, Row0067Part07.hi⟩,
  ⟨highNodesPart08, Row0067Part08.hi⟩,
  ⟨highNodesPart09, Row0067Part09.hi⟩,
  ⟨highNodesPart10, Row0067Part10.hi⟩,
  ⟨highNodesPart11, Row0067Part11.hi⟩,
  ⟨highNodesPart12, Row0067Part12.hi⟩,
  ⟨highNodesPart13, Row0067Part13.hi⟩,
  ⟨highNodesPart14, Row0067Part14.hi⟩,
  ⟨highNodesPart15, Row0067Part15.hi⟩,
  ⟨highNodesPart16, Row0067Part16.hi⟩,
  ⟨highNodesPart17, Row0067Part17.hi⟩,
  ⟨highNodesPart18, Row0067Part18.hi⟩,
  ⟨highNodesPart19, Row0067Part19.hi⟩,
  ⟨highNodesPart20, Row0067Part20.hi⟩,
  ⟨highNodesPart21, Row0067Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x7bcb678c2ca64d934716665116e324eb7502459c635fbaae77375dc1ea2f3480c2dc40ea904c398b198540ff929732633ec68a8ec1d9286822b90418de877df1636b798ea4e1e8548d4bee22ca8a2efe2a8fc86a590da028d9c6c5126cfa005844cb6c2ad1829bff4fad68fb0886686f33e686c16826af1d2aa73c670a1d1914f5bb5c7aefc494e38a9c24fa9cb30db8db32926201aee6d4e183e6f441020a73377e570630e7a9d68368b0eaae6401f490c5d4cbe4bae9a455f42d261115800424b8a74c3efdd0dba3e41855519c0656608a4aabbb62d25b6e6670582828598fc3b3bb8ec1c14d1b35aa1ff82a49f4232857a8bc39d3a52663a0986cacbd72141671e640dc4ad988147f4532d49e62672dea4741b24a51d1db4dafe82bc33d6b3799c06c0e02697326bcd61c0b2c4da9815e9fa87b67af68455dcc14839d8851c47c8a5ef7eed8b4a8ff4367f5da056c37cd8311f3aa31cd5d63036c705584d4b977a1c82fdc90737da542dee31e0cbfbd86f4c0476c5efbe1cbe50633be8957f61f0f8ce129f2eb9984e86f5c9060377dcfb408342a8334b5623649e3902b7066828fce23858f4c691288816db5f8e849 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0067Part00.hi_sum,
    Row0067Part01.hi_sum,
    Row0067Part02.hi_sum,
    Row0067Part03.hi_sum,
    Row0067Part04.hi_sum,
    Row0067Part05.hi_sum,
    Row0067Part06.hi_sum,
    Row0067Part07.hi_sum,
    Row0067Part08.hi_sum,
    Row0067Part09.hi_sum,
    Row0067Part10.hi_sum,
    Row0067Part11.hi_sum,
    Row0067Part12.hi_sum,
    Row0067Part13.hi_sum,
    Row0067Part14.hi_sum,
    Row0067Part15.hi_sum,
    Row0067Part16.hi_sum,
    Row0067Part17.hi_sum,
    Row0067Part18.hi_sum,
    Row0067Part19.hi_sum,
    Row0067Part20.hi_sum,
    Row0067Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (66 : Fin 1000) = true := by
  have hlo : (rowAt (66 : Fin 1000).val).lo = 0x7bcb678c2ca64d934716665116e324eb7502459c635fbaae77375dc1ea2f3480c2dc40ea904c398b198540ff929732633ec68a8ec1d9286822b90418de877df1636b798ea4e1e8548d4bee22ca8a2efe2a8fc86a590da028d9c6c5126cfa005844cb6c2ad1829bff4fad68fb0886686f33e686c16826af1d2aa73c670a1d1914f5bb5c7aefc494e38a9c24fa9cb30db8db32926201aee6d4e183e6f441020a73377e570630e7a9d68368b0eaae6401f490c5d4cbe4bae9a455f42d261115800424b8a74c3efdd0dba3e41855519c0656608a4aabbb62d25b6e6670582828598fc3b3bb8ec1c14d1b35aa1ff82a49f4232857a8bc39d3a52663a0986cacbd72141671e640dc4ad988147f4532d49e62672dea4741b24a51d1db4dafe82bc33d6b3799c06c0e02697326bcd61c0b2c4da9815e9fa87b67af68455dcc14839d8851c47c8a5ef7eed8b4a8ff4367f5da056c37cd8311f3aa31cd5d63036c705584d4b977a1c82fdc90737da542dee31e0cbfbd86f4c0476c5efbe1cbe50633be8957f61f0f8ce129f2eb9984e86f5c9060377dcfb408342a8334b5623649e3902b7066828fce23858f4c691288816db5f8e844 := by decide +kernel
  have hden : bracketDen (focusAt (66 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x7bcb678c2ca64d934716665116e324eb7502459c635fbaae77375dc1ea2f3480c2dc40ea904c398b198540ff929732633ec68a8ec1d9286822b90418de877df1636b798ea4e1e8548d4bee22ca8a2efe2a8fc86a590da028d9c6c5126cfa005844cb6c2ad1829bff4fad68fb0886686f33e686c16826af1d2aa73c670a1d1914f5bb5c7aefc494e38a9c24fa9cb30db8db32926201aee6d4e183e6f441020a73377e570630e7a9d68368b0eaae6401f490c5d4cbe4bae9a455f42d261115800424b8a74c3efdd0dba3e41855519c0656608a4aabbb62d25b6e6670582828598fc3b3bb8ec1c14d1b35aa1ff82a49f4232857a8bc39d3a52663a0986cacbd72141671e640dc4ad988147f4532d49e62672dea4741b24a51d1db4dafe82bc33d6b3799c06c0e02697326bcd61c0b2c4da9815e9fa87b67af68455dcc14839d8851c47c8a5ef7eed8b4a8ff4367f5da056c37cd8311f3aa31cd5d63036c705584d4b977a1c82fdc90737da542dee31e0cbfbd86f4c0476c5efbe1cbe50633be8957f61f0f8ce129f2eb9984e86f5c9060377dcfb408342a8334b5623649e3902b7066828fce23858f4c691288816db5f8e844 : ℤ) + 5 = 0x7bcb678c2ca64d934716665116e324eb7502459c635fbaae77375dc1ea2f3480c2dc40ea904c398b198540ff929732633ec68a8ec1d9286822b90418de877df1636b798ea4e1e8548d4bee22ca8a2efe2a8fc86a590da028d9c6c5126cfa005844cb6c2ad1829bff4fad68fb0886686f33e686c16826af1d2aa73c670a1d1914f5bb5c7aefc494e38a9c24fa9cb30db8db32926201aee6d4e183e6f441020a73377e570630e7a9d68368b0eaae6401f490c5d4cbe4bae9a455f42d261115800424b8a74c3efdd0dba3e41855519c0656608a4aabbb62d25b6e6670582828598fc3b3bb8ec1c14d1b35aa1ff82a49f4232857a8bc39d3a52663a0986cacbd72141671e640dc4ad988147f4532d49e62672dea4741b24a51d1db4dafe82bc33d6b3799c06c0e02697326bcd61c0b2c4da9815e9fa87b67af68455dcc14839d8851c47c8a5ef7eed8b4a8ff4367f5da056c37cd8311f3aa31cd5d63036c705584d4b977a1c82fdc90737da542dee31e0cbfbd86f4c0476c5efbe1cbe50633be8957f61f0f8ce129f2eb9984e86f5c9060377dcfb408342a8334b5623649e3902b7066828fce23858f4c691288816db5f8e849 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0067 :
    betaHardy (catalogLo (66 : Fin 1000)) * betaHardy (catalogHi (66 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
