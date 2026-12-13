import Fujii.HardyHigh.Row0082Part00
import Fujii.HardyHigh.Row0082Part01
import Fujii.HardyHigh.Row0082Part02
import Fujii.HardyHigh.Row0082Part03
import Fujii.HardyHigh.Row0082Part04
import Fujii.HardyHigh.Row0082Part05
import Fujii.HardyHigh.Row0082Part06
import Fujii.HardyHigh.Row0082Part07
import Fujii.HardyHigh.Row0082Part08
import Fujii.HardyHigh.Row0082Part09
import Fujii.HardyHigh.Row0082Part10
import Fujii.HardyHigh.Row0082Part11
import Fujii.HardyHigh.Row0082Part12
import Fujii.HardyHigh.Row0082Part13
import Fujii.HardyHigh.Row0082Part14
import Fujii.HardyHigh.Row0082Part15
import Fujii.HardyHigh.Row0082Part16
import Fujii.HardyHigh.Row0082Part17
import Fujii.HardyHigh.Row0082Part18
import Fujii.HardyHigh.Row0082Part19
import Fujii.HardyHigh.Row0082Part20
import Fujii.HardyHigh.Row0082Part21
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
  ⟨highNodesPart00, Row0082Part00.lo⟩,
  ⟨highNodesPart01, Row0082Part01.lo⟩,
  ⟨highNodesPart02, Row0082Part02.lo⟩,
  ⟨highNodesPart03, Row0082Part03.lo⟩,
  ⟨highNodesPart04, Row0082Part04.lo⟩,
  ⟨highNodesPart05, Row0082Part05.lo⟩,
  ⟨highNodesPart06, Row0082Part06.lo⟩,
  ⟨highNodesPart07, Row0082Part07.lo⟩,
  ⟨highNodesPart08, Row0082Part08.lo⟩,
  ⟨highNodesPart09, Row0082Part09.lo⟩,
  ⟨highNodesPart10, Row0082Part10.lo⟩,
  ⟨highNodesPart11, Row0082Part11.lo⟩,
  ⟨highNodesPart12, Row0082Part12.lo⟩,
  ⟨highNodesPart13, Row0082Part13.lo⟩,
  ⟨highNodesPart14, Row0082Part14.lo⟩,
  ⟨highNodesPart15, Row0082Part15.lo⟩,
  ⟨highNodesPart16, Row0082Part16.lo⟩,
  ⟨highNodesPart17, Row0082Part17.lo⟩,
  ⟨highNodesPart18, Row0082Part18.lo⟩,
  ⟨highNodesPart19, Row0082Part19.lo⟩,
  ⟨highNodesPart20, Row0082Part20.lo⟩,
  ⟨highNodesPart21, Row0082Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x90fa691aecd202bd42b2a6342e1174203141a23b41c923398a9a4a63fbd30f00781aeb1dbd6f3309b8bd1063aafecef30ec0428141c5d5e4e651e7297d9b2f558316d5d2a8c19ba7bdfa5d1b9dfd866e2bfa492459e475d04b6fac885bec12589c1c68a98013538c16bc6f4b4a6bdc85f0445d9538057ec8b651065f64e406ef2d4ca78b9cac80cfb4dd2f644f87d196c0f50b07793d4936c424b7df05290e6eadc6cef2bb35ce1e65f88d0f7a507182d5a913111073ce864e9e9dfc9cd40bd8fc763d7b42a70b7a413bfd5d7f10006a3f937874497f7ff84d70d3ed69297e55ad0d06c2f6709cf059bc9f609585962b8f2bfe8c129a1f155bfb218b2aa1c94c59430ddf6fb437f3d662f3b3aedc9e8a2084ee48d200c06d4e94439db6e4cec460004c4e414498e4afade9e4729db656c7f34d156b5546c6063d99cffa66dd096df45c919cd8c1c6bfa632c89096fee6ec253992f9b968020ead5271721d760259c8155c22bac7c09ab592d4131f781e609e5d21e2be9bdcc25ede78ffb70bef87333b20a3dd93e9153145b557d90da41d504dc4109033c9ad4085dda2b905cea9507a60f6a948f75157d008956d02cf36 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0082Part00.lo_sum,
    Row0082Part01.lo_sum,
    Row0082Part02.lo_sum,
    Row0082Part03.lo_sum,
    Row0082Part04.lo_sum,
    Row0082Part05.lo_sum,
    Row0082Part06.lo_sum,
    Row0082Part07.lo_sum,
    Row0082Part08.lo_sum,
    Row0082Part09.lo_sum,
    Row0082Part10.lo_sum,
    Row0082Part11.lo_sum,
    Row0082Part12.lo_sum,
    Row0082Part13.lo_sum,
    Row0082Part14.lo_sum,
    Row0082Part15.lo_sum,
    Row0082Part16.lo_sum,
    Row0082Part17.lo_sum,
    Row0082Part18.lo_sum,
    Row0082Part19.lo_sum,
    Row0082Part20.lo_sum,
    Row0082Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0082Part00.hi⟩,
  ⟨highNodesPart01, Row0082Part01.hi⟩,
  ⟨highNodesPart02, Row0082Part02.hi⟩,
  ⟨highNodesPart03, Row0082Part03.hi⟩,
  ⟨highNodesPart04, Row0082Part04.hi⟩,
  ⟨highNodesPart05, Row0082Part05.hi⟩,
  ⟨highNodesPart06, Row0082Part06.hi⟩,
  ⟨highNodesPart07, Row0082Part07.hi⟩,
  ⟨highNodesPart08, Row0082Part08.hi⟩,
  ⟨highNodesPart09, Row0082Part09.hi⟩,
  ⟨highNodesPart10, Row0082Part10.hi⟩,
  ⟨highNodesPart11, Row0082Part11.hi⟩,
  ⟨highNodesPart12, Row0082Part12.hi⟩,
  ⟨highNodesPart13, Row0082Part13.hi⟩,
  ⟨highNodesPart14, Row0082Part14.hi⟩,
  ⟨highNodesPart15, Row0082Part15.hi⟩,
  ⟨highNodesPart16, Row0082Part16.hi⟩,
  ⟨highNodesPart17, Row0082Part17.hi⟩,
  ⟨highNodesPart18, Row0082Part18.hi⟩,
  ⟨highNodesPart19, Row0082Part19.hi⟩,
  ⟨highNodesPart20, Row0082Part20.hi⟩,
  ⟨highNodesPart21, Row0082Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x90fa691aecd202bd42b2a6342e1174203141a23b41c923398a9a4a63fbd30f00781aeb1dbd6f3309b8bd1063aafecef30ec0428141c5d5e4e651e7297d9b2f558316d5d2a8c19ba7bdfa5d1b9dfd866e2bfa492459e475d04b6fac885bec12589c1c68a98013538c16bc6f4b4a6bdc85f0445d9538057ec8b651065f64e406ef2d4ca78b9cac80cfb4dd2f644f87d196c0f50b07793d4936c424b7df05290e6eadc6cef2bb35ce1e65f88d0f7a507182d5a913111073ce864e9e9dfc9cd40bd8fc763d7b42a70b7a413bfd5d7f10006a3f937874497f7ff84d70d3ed69297e55ad0d06c2f6709cf059bc9f609585962b8f2bfe8c129a1f155bfb218b2aa1c94c59430ddf6fb437f3d662f3b3aedc9e8a2084ee48d200c06d4e94439db6e4cec460004c4e414498e4afade9e4729db656c7f34d156b5546c6063d99cffa66dd096df45c919cd8c1c6bfa632c89096fee6ec253992f9b968020ead5271721d760259c8155c22bac7c09ab592d4131f781e609e5d21e2be9bdcc25ede78ffb70bef87333b20a3dd93e9153145b557d90da41d504dc4109033c9ad4085dda2b905cea9507a60f6a948f75157d008956d02cf3b (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0082Part00.hi_sum,
    Row0082Part01.hi_sum,
    Row0082Part02.hi_sum,
    Row0082Part03.hi_sum,
    Row0082Part04.hi_sum,
    Row0082Part05.hi_sum,
    Row0082Part06.hi_sum,
    Row0082Part07.hi_sum,
    Row0082Part08.hi_sum,
    Row0082Part09.hi_sum,
    Row0082Part10.hi_sum,
    Row0082Part11.hi_sum,
    Row0082Part12.hi_sum,
    Row0082Part13.hi_sum,
    Row0082Part14.hi_sum,
    Row0082Part15.hi_sum,
    Row0082Part16.hi_sum,
    Row0082Part17.hi_sum,
    Row0082Part18.hi_sum,
    Row0082Part19.hi_sum,
    Row0082Part20.hi_sum,
    Row0082Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (81 : Fin 1000) = true := by
  have hlo : (rowAt (81 : Fin 1000).val).lo = 0x90fa691aecd202bd42b2a6342e1174203141a23b41c923398a9a4a63fbd30f00781aeb1dbd6f3309b8bd1063aafecef30ec0428141c5d5e4e651e7297d9b2f558316d5d2a8c19ba7bdfa5d1b9dfd866e2bfa492459e475d04b6fac885bec12589c1c68a98013538c16bc6f4b4a6bdc85f0445d9538057ec8b651065f64e406ef2d4ca78b9cac80cfb4dd2f644f87d196c0f50b07793d4936c424b7df05290e6eadc6cef2bb35ce1e65f88d0f7a507182d5a913111073ce864e9e9dfc9cd40bd8fc763d7b42a70b7a413bfd5d7f10006a3f937874497f7ff84d70d3ed69297e55ad0d06c2f6709cf059bc9f609585962b8f2bfe8c129a1f155bfb218b2aa1c94c59430ddf6fb437f3d662f3b3aedc9e8a2084ee48d200c06d4e94439db6e4cec460004c4e414498e4afade9e4729db656c7f34d156b5546c6063d99cffa66dd096df45c919cd8c1c6bfa632c89096fee6ec253992f9b968020ead5271721d760259c8155c22bac7c09ab592d4131f781e609e5d21e2be9bdcc25ede78ffb70bef87333b20a3dd93e9153145b557d90da41d504dc4109033c9ad4085dda2b905cea9507a60f6a948f75157d008956d02cf36 := by decide +kernel
  have hden : bracketDen (focusAt (81 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x90fa691aecd202bd42b2a6342e1174203141a23b41c923398a9a4a63fbd30f00781aeb1dbd6f3309b8bd1063aafecef30ec0428141c5d5e4e651e7297d9b2f558316d5d2a8c19ba7bdfa5d1b9dfd866e2bfa492459e475d04b6fac885bec12589c1c68a98013538c16bc6f4b4a6bdc85f0445d9538057ec8b651065f64e406ef2d4ca78b9cac80cfb4dd2f644f87d196c0f50b07793d4936c424b7df05290e6eadc6cef2bb35ce1e65f88d0f7a507182d5a913111073ce864e9e9dfc9cd40bd8fc763d7b42a70b7a413bfd5d7f10006a3f937874497f7ff84d70d3ed69297e55ad0d06c2f6709cf059bc9f609585962b8f2bfe8c129a1f155bfb218b2aa1c94c59430ddf6fb437f3d662f3b3aedc9e8a2084ee48d200c06d4e94439db6e4cec460004c4e414498e4afade9e4729db656c7f34d156b5546c6063d99cffa66dd096df45c919cd8c1c6bfa632c89096fee6ec253992f9b968020ead5271721d760259c8155c22bac7c09ab592d4131f781e609e5d21e2be9bdcc25ede78ffb70bef87333b20a3dd93e9153145b557d90da41d504dc4109033c9ad4085dda2b905cea9507a60f6a948f75157d008956d02cf36 : ℤ) + 5 = 0x90fa691aecd202bd42b2a6342e1174203141a23b41c923398a9a4a63fbd30f00781aeb1dbd6f3309b8bd1063aafecef30ec0428141c5d5e4e651e7297d9b2f558316d5d2a8c19ba7bdfa5d1b9dfd866e2bfa492459e475d04b6fac885bec12589c1c68a98013538c16bc6f4b4a6bdc85f0445d9538057ec8b651065f64e406ef2d4ca78b9cac80cfb4dd2f644f87d196c0f50b07793d4936c424b7df05290e6eadc6cef2bb35ce1e65f88d0f7a507182d5a913111073ce864e9e9dfc9cd40bd8fc763d7b42a70b7a413bfd5d7f10006a3f937874497f7ff84d70d3ed69297e55ad0d06c2f6709cf059bc9f609585962b8f2bfe8c129a1f155bfb218b2aa1c94c59430ddf6fb437f3d662f3b3aedc9e8a2084ee48d200c06d4e94439db6e4cec460004c4e414498e4afade9e4729db656c7f34d156b5546c6063d99cffa66dd096df45c919cd8c1c6bfa632c89096fee6ec253992f9b968020ead5271721d760259c8155c22bac7c09ab592d4131f781e609e5d21e2be9bdcc25ede78ffb70bef87333b20a3dd93e9153145b557d90da41d504dc4109033c9ad4085dda2b905cea9507a60f6a948f75157d008956d02cf3b by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0082 :
    betaHardy (catalogLo (81 : Fin 1000)) * betaHardy (catalogHi (81 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
