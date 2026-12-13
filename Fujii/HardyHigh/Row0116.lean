import Fujii.HardyHigh.Row0116Part00
import Fujii.HardyHigh.Row0116Part01
import Fujii.HardyHigh.Row0116Part02
import Fujii.HardyHigh.Row0116Part03
import Fujii.HardyHigh.Row0116Part04
import Fujii.HardyHigh.Row0116Part05
import Fujii.HardyHigh.Row0116Part06
import Fujii.HardyHigh.Row0116Part07
import Fujii.HardyHigh.Row0116Part08
import Fujii.HardyHigh.Row0116Part09
import Fujii.HardyHigh.Row0116Part10
import Fujii.HardyHigh.Row0116Part11
import Fujii.HardyHigh.Row0116Part12
import Fujii.HardyHigh.Row0116Part13
import Fujii.HardyHigh.Row0116Part14
import Fujii.HardyHigh.Row0116Part15
import Fujii.HardyHigh.Row0116Part16
import Fujii.HardyHigh.Row0116Part17
import Fujii.HardyHigh.Row0116Part18
import Fujii.HardyHigh.Row0116Part19
import Fujii.HardyHigh.Row0116Part20
import Fujii.HardyHigh.Row0116Part21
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
  ⟨highNodesPart00, Row0116Part00.lo⟩,
  ⟨highNodesPart01, Row0116Part01.lo⟩,
  ⟨highNodesPart02, Row0116Part02.lo⟩,
  ⟨highNodesPart03, Row0116Part03.lo⟩,
  ⟨highNodesPart04, Row0116Part04.lo⟩,
  ⟨highNodesPart05, Row0116Part05.lo⟩,
  ⟨highNodesPart06, Row0116Part06.lo⟩,
  ⟨highNodesPart07, Row0116Part07.lo⟩,
  ⟨highNodesPart08, Row0116Part08.lo⟩,
  ⟨highNodesPart09, Row0116Part09.lo⟩,
  ⟨highNodesPart10, Row0116Part10.lo⟩,
  ⟨highNodesPart11, Row0116Part11.lo⟩,
  ⟨highNodesPart12, Row0116Part12.lo⟩,
  ⟨highNodesPart13, Row0116Part13.lo⟩,
  ⟨highNodesPart14, Row0116Part14.lo⟩,
  ⟨highNodesPart15, Row0116Part15.lo⟩,
  ⟨highNodesPart16, Row0116Part16.lo⟩,
  ⟨highNodesPart17, Row0116Part17.lo⟩,
  ⟨highNodesPart18, Row0116Part18.lo⟩,
  ⟨highNodesPart19, Row0116Part19.lo⟩,
  ⟨highNodesPart20, Row0116Part20.lo⟩,
  ⟨highNodesPart21, Row0116Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xbe5f0626b8e05d2d70ba1ab1e0938e9b57e76aafdd2a5a98d624b4bfb005298d47817a5b22f59942769f980eb9a1f4baec9db5c9b197c8ed1ec709c7e8a9b6d9edba00e5ca50090d6f1a6a698779acc38c970db307de1242191c46acb5ca080f0aeb1122b0eaaa0bacf17776df0a748154009eedfdff4233fd5027a0a51b35f8b466e3334760952152d940e707139117940cad69855c736156f9400aec3638a98a1c473e59356558fee138afb54a91eb7d06f15ed486ee423080d840b1f76ec556bd4ff4d4737c4789cbbca0c827818f3b20471043014ee7cb12c6230428f1449d351cdc1e470bca816a5a1b3f33f08e81202994914b094977c4523aebbbcd11c3d42377732597c9b8706342044103f6661fc556bf12fe1977c97b4f8c335734308fbc2650313329f0feeff7eea143e2f8177af8288800fd47f0925d7cd6c543f52769f70ee7221b577d4c748c20eeadaf3cc2c871f55281eb9ccdc67841a671db4082547e37d951f779fe4e3b677befbf66fdefbe82a6703f4356b8a869e704e8251065c48855d3cf2eb3979cc3b91475c44d19765894fbeba876a6a102f3b0537ba3a9554b50eb42c32e3382a82bc825 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0116Part00.lo_sum,
    Row0116Part01.lo_sum,
    Row0116Part02.lo_sum,
    Row0116Part03.lo_sum,
    Row0116Part04.lo_sum,
    Row0116Part05.lo_sum,
    Row0116Part06.lo_sum,
    Row0116Part07.lo_sum,
    Row0116Part08.lo_sum,
    Row0116Part09.lo_sum,
    Row0116Part10.lo_sum,
    Row0116Part11.lo_sum,
    Row0116Part12.lo_sum,
    Row0116Part13.lo_sum,
    Row0116Part14.lo_sum,
    Row0116Part15.lo_sum,
    Row0116Part16.lo_sum,
    Row0116Part17.lo_sum,
    Row0116Part18.lo_sum,
    Row0116Part19.lo_sum,
    Row0116Part20.lo_sum,
    Row0116Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0116Part00.hi⟩,
  ⟨highNodesPart01, Row0116Part01.hi⟩,
  ⟨highNodesPart02, Row0116Part02.hi⟩,
  ⟨highNodesPart03, Row0116Part03.hi⟩,
  ⟨highNodesPart04, Row0116Part04.hi⟩,
  ⟨highNodesPart05, Row0116Part05.hi⟩,
  ⟨highNodesPart06, Row0116Part06.hi⟩,
  ⟨highNodesPart07, Row0116Part07.hi⟩,
  ⟨highNodesPart08, Row0116Part08.hi⟩,
  ⟨highNodesPart09, Row0116Part09.hi⟩,
  ⟨highNodesPart10, Row0116Part10.hi⟩,
  ⟨highNodesPart11, Row0116Part11.hi⟩,
  ⟨highNodesPart12, Row0116Part12.hi⟩,
  ⟨highNodesPart13, Row0116Part13.hi⟩,
  ⟨highNodesPart14, Row0116Part14.hi⟩,
  ⟨highNodesPart15, Row0116Part15.hi⟩,
  ⟨highNodesPart16, Row0116Part16.hi⟩,
  ⟨highNodesPart17, Row0116Part17.hi⟩,
  ⟨highNodesPart18, Row0116Part18.hi⟩,
  ⟨highNodesPart19, Row0116Part19.hi⟩,
  ⟨highNodesPart20, Row0116Part20.hi⟩,
  ⟨highNodesPart21, Row0116Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xbe5f0626b8e05d2d70ba1ab1e0938e9b57e76aafdd2a5a98d624b4bfb005298d47817a5b22f59942769f980eb9a1f4baec9db5c9b197c8ed1ec709c7e8a9b6d9edba00e5ca50090d6f1a6a698779acc38c970db307de1242191c46acb5ca080f0aeb1122b0eaaa0bacf17776df0a748154009eedfdff4233fd5027a0a51b35f8b466e3334760952152d940e707139117940cad69855c736156f9400aec3638a98a1c473e59356558fee138afb54a91eb7d06f15ed486ee423080d840b1f76ec556bd4ff4d4737c4789cbbca0c827818f3b20471043014ee7cb12c6230428f1449d351cdc1e470bca816a5a1b3f33f08e81202994914b094977c4523aebbbcd11c3d42377732597c9b8706342044103f6661fc556bf12fe1977c97b4f8c335734308fbc2650313329f0feeff7eea143e2f8177af8288800fd47f0925d7cd6c543f52769f70ee7221b577d4c748c20eeadaf3cc2c871f55281eb9ccdc67841a671db4082547e37d951f779fe4e3b677befbf66fdefbe82a6703f4356b8a869e704e8251065c48855d3cf2eb3979cc3b91475c44d19765894fbeba876a6a102f3b0537ba3a9554b50eb42c32e3382a82bc82a (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0116Part00.hi_sum,
    Row0116Part01.hi_sum,
    Row0116Part02.hi_sum,
    Row0116Part03.hi_sum,
    Row0116Part04.hi_sum,
    Row0116Part05.hi_sum,
    Row0116Part06.hi_sum,
    Row0116Part07.hi_sum,
    Row0116Part08.hi_sum,
    Row0116Part09.hi_sum,
    Row0116Part10.hi_sum,
    Row0116Part11.hi_sum,
    Row0116Part12.hi_sum,
    Row0116Part13.hi_sum,
    Row0116Part14.hi_sum,
    Row0116Part15.hi_sum,
    Row0116Part16.hi_sum,
    Row0116Part17.hi_sum,
    Row0116Part18.hi_sum,
    Row0116Part19.hi_sum,
    Row0116Part20.hi_sum,
    Row0116Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (115 : Fin 1000) = true := by
  have hlo : (rowAt (115 : Fin 1000).val).lo = 0xbe5f0626b8e05d2d70ba1ab1e0938e9b57e76aafdd2a5a98d624b4bfb005298d47817a5b22f59942769f980eb9a1f4baec9db5c9b197c8ed1ec709c7e8a9b6d9edba00e5ca50090d6f1a6a698779acc38c970db307de1242191c46acb5ca080f0aeb1122b0eaaa0bacf17776df0a748154009eedfdff4233fd5027a0a51b35f8b466e3334760952152d940e707139117940cad69855c736156f9400aec3638a98a1c473e59356558fee138afb54a91eb7d06f15ed486ee423080d840b1f76ec556bd4ff4d4737c4789cbbca0c827818f3b20471043014ee7cb12c6230428f1449d351cdc1e470bca816a5a1b3f33f08e81202994914b094977c4523aebbbcd11c3d42377732597c9b8706342044103f6661fc556bf12fe1977c97b4f8c335734308fbc2650313329f0feeff7eea143e2f8177af8288800fd47f0925d7cd6c543f52769f70ee7221b577d4c748c20eeadaf3cc2c871f55281eb9ccdc67841a671db4082547e37d951f779fe4e3b677befbf66fdefbe82a6703f4356b8a869e704e8251065c48855d3cf2eb3979cc3b91475c44d19765894fbeba876a6a102f3b0537ba3a9554b50eb42c32e3382a82bc825 := by decide +kernel
  have hden : bracketDen (focusAt (115 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xbe5f0626b8e05d2d70ba1ab1e0938e9b57e76aafdd2a5a98d624b4bfb005298d47817a5b22f59942769f980eb9a1f4baec9db5c9b197c8ed1ec709c7e8a9b6d9edba00e5ca50090d6f1a6a698779acc38c970db307de1242191c46acb5ca080f0aeb1122b0eaaa0bacf17776df0a748154009eedfdff4233fd5027a0a51b35f8b466e3334760952152d940e707139117940cad69855c736156f9400aec3638a98a1c473e59356558fee138afb54a91eb7d06f15ed486ee423080d840b1f76ec556bd4ff4d4737c4789cbbca0c827818f3b20471043014ee7cb12c6230428f1449d351cdc1e470bca816a5a1b3f33f08e81202994914b094977c4523aebbbcd11c3d42377732597c9b8706342044103f6661fc556bf12fe1977c97b4f8c335734308fbc2650313329f0feeff7eea143e2f8177af8288800fd47f0925d7cd6c543f52769f70ee7221b577d4c748c20eeadaf3cc2c871f55281eb9ccdc67841a671db4082547e37d951f779fe4e3b677befbf66fdefbe82a6703f4356b8a869e704e8251065c48855d3cf2eb3979cc3b91475c44d19765894fbeba876a6a102f3b0537ba3a9554b50eb42c32e3382a82bc825 : ℤ) + 5 = 0xbe5f0626b8e05d2d70ba1ab1e0938e9b57e76aafdd2a5a98d624b4bfb005298d47817a5b22f59942769f980eb9a1f4baec9db5c9b197c8ed1ec709c7e8a9b6d9edba00e5ca50090d6f1a6a698779acc38c970db307de1242191c46acb5ca080f0aeb1122b0eaaa0bacf17776df0a748154009eedfdff4233fd5027a0a51b35f8b466e3334760952152d940e707139117940cad69855c736156f9400aec3638a98a1c473e59356558fee138afb54a91eb7d06f15ed486ee423080d840b1f76ec556bd4ff4d4737c4789cbbca0c827818f3b20471043014ee7cb12c6230428f1449d351cdc1e470bca816a5a1b3f33f08e81202994914b094977c4523aebbbcd11c3d42377732597c9b8706342044103f6661fc556bf12fe1977c97b4f8c335734308fbc2650313329f0feeff7eea143e2f8177af8288800fd47f0925d7cd6c543f52769f70ee7221b577d4c748c20eeadaf3cc2c871f55281eb9ccdc67841a671db4082547e37d951f779fe4e3b677befbf66fdefbe82a6703f4356b8a869e704e8251065c48855d3cf2eb3979cc3b91475c44d19765894fbeba876a6a102f3b0537ba3a9554b50eb42c32e3382a82bc82a by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0116 :
    betaHardy (catalogLo (115 : Fin 1000)) * betaHardy (catalogHi (115 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
