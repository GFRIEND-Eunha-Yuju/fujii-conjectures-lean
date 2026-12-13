import Fujii.HardyHigh.Row0009Part00
import Fujii.HardyHigh.Row0009Part01
import Fujii.HardyHigh.Row0009Part02
import Fujii.HardyHigh.Row0009Part03
import Fujii.HardyHigh.Row0009Part04
import Fujii.HardyHigh.Row0009Part05
import Fujii.HardyHigh.Row0009Part06
import Fujii.HardyHigh.Row0009Part07
import Fujii.HardyHigh.Row0009Part08
import Fujii.HardyHigh.Row0009Part09
import Fujii.HardyHigh.Row0009Part10
import Fujii.HardyHigh.Row0009Part11
import Fujii.HardyHigh.Row0009Part12
import Fujii.HardyHigh.Row0009Part13
import Fujii.HardyHigh.Row0009Part14
import Fujii.HardyHigh.Row0009Part15
import Fujii.HardyHigh.Row0009Part16
import Fujii.HardyHigh.Row0009Part17
import Fujii.HardyHigh.Row0009Part18
import Fujii.HardyHigh.Row0009Part19
import Fujii.HardyHigh.Row0009Part20
import Fujii.HardyHigh.Row0009Part21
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
  ⟨highNodesPart00, Row0009Part00.lo⟩,
  ⟨highNodesPart01, Row0009Part01.lo⟩,
  ⟨highNodesPart02, Row0009Part02.lo⟩,
  ⟨highNodesPart03, Row0009Part03.lo⟩,
  ⟨highNodesPart04, Row0009Part04.lo⟩,
  ⟨highNodesPart05, Row0009Part05.lo⟩,
  ⟨highNodesPart06, Row0009Part06.lo⟩,
  ⟨highNodesPart07, Row0009Part07.lo⟩,
  ⟨highNodesPart08, Row0009Part08.lo⟩,
  ⟨highNodesPart09, Row0009Part09.lo⟩,
  ⟨highNodesPart10, Row0009Part10.lo⟩,
  ⟨highNodesPart11, Row0009Part11.lo⟩,
  ⟨highNodesPart12, Row0009Part12.lo⟩,
  ⟨highNodesPart13, Row0009Part13.lo⟩,
  ⟨highNodesPart14, Row0009Part14.lo⟩,
  ⟨highNodesPart15, Row0009Part15.lo⟩,
  ⟨highNodesPart16, Row0009Part16.lo⟩,
  ⟨highNodesPart17, Row0009Part17.lo⟩,
  ⟨highNodesPart18, Row0009Part18.lo⟩,
  ⟨highNodesPart19, Row0009Part19.lo⟩,
  ⟨highNodesPart20, Row0009Part20.lo⟩,
  ⟨highNodesPart21, Row0009Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x1c5c10ff0dcfee35a41d1d9977e36a40dd8685c8388fbf65a60439567705cbecdaaf4886864780f7681afb5c2e65f87dfa65b027713ff62b67957db93c6ee96c62a3e382a151395d1926e591ee6e3b5273d539301b5c6d0bd7090ad4225bba13d6104cfc81b6894efb167654ca7346761e9fd00ede3feb65bf4089dc3961bbb4309a094f97902104865f4393b11f6121ba4d6fdfec6a74cadeeb6f2c7898bc41ad9a61c1bc8d559446b33d626aedd4b19d45776d800e7773fd7789286386058a80b4818240089a49052f37ca8bbfb71bc824ebb5c9ac2b63dc8acb375a9ee59714ce0c3e4ea49c569d99f6ffde0491a47a5504bbd2b57e792a67dd116a19f76ddb4976e7e5d4a9d5a20a49111d33ba53d6540e3ead7703277f4547f7427393da175a6c85d883ec09f0cc30fe8a7812b375cef94708f36f18d676c9ed422da22f9382e2751520891c7be0ecf8440e4c0bd817d4f12e97b3848a96c3350da93fbc98d3c063ad1e0b0f44ab83741479ec1d41e0f9b74addec76d4e722eb2ffaed57c728a0e2cd3896388bda1eb73859d5fe870f5fa4d1a347d07d73189bae0e77ed0f0ccdd8e79504db946f2da21970368e98 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0009Part00.lo_sum,
    Row0009Part01.lo_sum,
    Row0009Part02.lo_sum,
    Row0009Part03.lo_sum,
    Row0009Part04.lo_sum,
    Row0009Part05.lo_sum,
    Row0009Part06.lo_sum,
    Row0009Part07.lo_sum,
    Row0009Part08.lo_sum,
    Row0009Part09.lo_sum,
    Row0009Part10.lo_sum,
    Row0009Part11.lo_sum,
    Row0009Part12.lo_sum,
    Row0009Part13.lo_sum,
    Row0009Part14.lo_sum,
    Row0009Part15.lo_sum,
    Row0009Part16.lo_sum,
    Row0009Part17.lo_sum,
    Row0009Part18.lo_sum,
    Row0009Part19.lo_sum,
    Row0009Part20.lo_sum,
    Row0009Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0009Part00.hi⟩,
  ⟨highNodesPart01, Row0009Part01.hi⟩,
  ⟨highNodesPart02, Row0009Part02.hi⟩,
  ⟨highNodesPart03, Row0009Part03.hi⟩,
  ⟨highNodesPart04, Row0009Part04.hi⟩,
  ⟨highNodesPart05, Row0009Part05.hi⟩,
  ⟨highNodesPart06, Row0009Part06.hi⟩,
  ⟨highNodesPart07, Row0009Part07.hi⟩,
  ⟨highNodesPart08, Row0009Part08.hi⟩,
  ⟨highNodesPart09, Row0009Part09.hi⟩,
  ⟨highNodesPart10, Row0009Part10.hi⟩,
  ⟨highNodesPart11, Row0009Part11.hi⟩,
  ⟨highNodesPart12, Row0009Part12.hi⟩,
  ⟨highNodesPart13, Row0009Part13.hi⟩,
  ⟨highNodesPart14, Row0009Part14.hi⟩,
  ⟨highNodesPart15, Row0009Part15.hi⟩,
  ⟨highNodesPart16, Row0009Part16.hi⟩,
  ⟨highNodesPart17, Row0009Part17.hi⟩,
  ⟨highNodesPart18, Row0009Part18.hi⟩,
  ⟨highNodesPart19, Row0009Part19.hi⟩,
  ⟨highNodesPart20, Row0009Part20.hi⟩,
  ⟨highNodesPart21, Row0009Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x1c5c10ff0dcfee35a41d1d9977e36a40dd8685c8388fbf65a60439567705cbecdaaf4886864780f7681afb5c2e65f87dfa65b027713ff62b67957db93c6ee96c62a3e382a151395d1926e591ee6e3b5273d539301b5c6d0bd7090ad4225bba13d6104cfc81b6894efb167654ca7346761e9fd00ede3feb65bf4089dc3961bbb4309a094f97902104865f4393b11f6121ba4d6fdfec6a74cadeeb6f2c7898bc41ad9a61c1bc8d559446b33d626aedd4b19d45776d800e7773fd7789286386058a80b4818240089a49052f37ca8bbfb71bc824ebb5c9ac2b63dc8acb375a9ee59714ce0c3e4ea49c569d99f6ffde0491a47a5504bbd2b57e792a67dd116a19f76ddb4976e7e5d4a9d5a20a49111d33ba53d6540e3ead7703277f4547f7427393da175a6c85d883ec09f0cc30fe8a7812b375cef94708f36f18d676c9ed422da22f9382e2751520891c7be0ecf8440e4c0bd817d4f12e97b3848a96c3350da93fbc98d3c063ad1e0b0f44ab83741479ec1d41e0f9b74addec76d4e722eb2ffaed57c728a0e2cd3896388bda1eb73859d5fe870f5fa4d1a347d07d73189bae0e77ed0f0ccdd8e79504db946f2da21970368e9d (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0009Part00.hi_sum,
    Row0009Part01.hi_sum,
    Row0009Part02.hi_sum,
    Row0009Part03.hi_sum,
    Row0009Part04.hi_sum,
    Row0009Part05.hi_sum,
    Row0009Part06.hi_sum,
    Row0009Part07.hi_sum,
    Row0009Part08.hi_sum,
    Row0009Part09.hi_sum,
    Row0009Part10.hi_sum,
    Row0009Part11.hi_sum,
    Row0009Part12.hi_sum,
    Row0009Part13.hi_sum,
    Row0009Part14.hi_sum,
    Row0009Part15.hi_sum,
    Row0009Part16.hi_sum,
    Row0009Part17.hi_sum,
    Row0009Part18.hi_sum,
    Row0009Part19.hi_sum,
    Row0009Part20.hi_sum,
    Row0009Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (8 : Fin 1000) = true := by
  have hlo : (rowAt (8 : Fin 1000).val).lo = 0x1c5c10ff0dcfee35a41d1d9977e36a40dd8685c8388fbf65a60439567705cbecdaaf4886864780f7681afb5c2e65f87dfa65b027713ff62b67957db93c6ee96c62a3e382a151395d1926e591ee6e3b5273d539301b5c6d0bd7090ad4225bba13d6104cfc81b6894efb167654ca7346761e9fd00ede3feb65bf4089dc3961bbb4309a094f97902104865f4393b11f6121ba4d6fdfec6a74cadeeb6f2c7898bc41ad9a61c1bc8d559446b33d626aedd4b19d45776d800e7773fd7789286386058a80b4818240089a49052f37ca8bbfb71bc824ebb5c9ac2b63dc8acb375a9ee59714ce0c3e4ea49c569d99f6ffde0491a47a5504bbd2b57e792a67dd116a19f76ddb4976e7e5d4a9d5a20a49111d33ba53d6540e3ead7703277f4547f7427393da175a6c85d883ec09f0cc30fe8a7812b375cef94708f36f18d676c9ed422da22f9382e2751520891c7be0ecf8440e4c0bd817d4f12e97b3848a96c3350da93fbc98d3c063ad1e0b0f44ab83741479ec1d41e0f9b74addec76d4e722eb2ffaed57c728a0e2cd3896388bda1eb73859d5fe870f5fa4d1a347d07d73189bae0e77ed0f0ccdd8e79504db946f2da21970368e98 := by decide +kernel
  have hden : bracketDen (focusAt (8 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x1c5c10ff0dcfee35a41d1d9977e36a40dd8685c8388fbf65a60439567705cbecdaaf4886864780f7681afb5c2e65f87dfa65b027713ff62b67957db93c6ee96c62a3e382a151395d1926e591ee6e3b5273d539301b5c6d0bd7090ad4225bba13d6104cfc81b6894efb167654ca7346761e9fd00ede3feb65bf4089dc3961bbb4309a094f97902104865f4393b11f6121ba4d6fdfec6a74cadeeb6f2c7898bc41ad9a61c1bc8d559446b33d626aedd4b19d45776d800e7773fd7789286386058a80b4818240089a49052f37ca8bbfb71bc824ebb5c9ac2b63dc8acb375a9ee59714ce0c3e4ea49c569d99f6ffde0491a47a5504bbd2b57e792a67dd116a19f76ddb4976e7e5d4a9d5a20a49111d33ba53d6540e3ead7703277f4547f7427393da175a6c85d883ec09f0cc30fe8a7812b375cef94708f36f18d676c9ed422da22f9382e2751520891c7be0ecf8440e4c0bd817d4f12e97b3848a96c3350da93fbc98d3c063ad1e0b0f44ab83741479ec1d41e0f9b74addec76d4e722eb2ffaed57c728a0e2cd3896388bda1eb73859d5fe870f5fa4d1a347d07d73189bae0e77ed0f0ccdd8e79504db946f2da21970368e98 : ℤ) + 5 = 0x1c5c10ff0dcfee35a41d1d9977e36a40dd8685c8388fbf65a60439567705cbecdaaf4886864780f7681afb5c2e65f87dfa65b027713ff62b67957db93c6ee96c62a3e382a151395d1926e591ee6e3b5273d539301b5c6d0bd7090ad4225bba13d6104cfc81b6894efb167654ca7346761e9fd00ede3feb65bf4089dc3961bbb4309a094f97902104865f4393b11f6121ba4d6fdfec6a74cadeeb6f2c7898bc41ad9a61c1bc8d559446b33d626aedd4b19d45776d800e7773fd7789286386058a80b4818240089a49052f37ca8bbfb71bc824ebb5c9ac2b63dc8acb375a9ee59714ce0c3e4ea49c569d99f6ffde0491a47a5504bbd2b57e792a67dd116a19f76ddb4976e7e5d4a9d5a20a49111d33ba53d6540e3ead7703277f4547f7427393da175a6c85d883ec09f0cc30fe8a7812b375cef94708f36f18d676c9ed422da22f9382e2751520891c7be0ecf8440e4c0bd817d4f12e97b3848a96c3350da93fbc98d3c063ad1e0b0f44ab83741479ec1d41e0f9b74addec76d4e722eb2ffaed57c728a0e2cd3896388bda1eb73859d5fe870f5fa4d1a347d07d73189bae0e77ed0f0ccdd8e79504db946f2da21970368e9d by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0009 :
    betaHardy (catalogLo (8 : Fin 1000)) * betaHardy (catalogHi (8 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
