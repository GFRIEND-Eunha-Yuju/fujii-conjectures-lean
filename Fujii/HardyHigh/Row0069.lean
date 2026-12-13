import Fujii.HardyHigh.Row0069Part00
import Fujii.HardyHigh.Row0069Part01
import Fujii.HardyHigh.Row0069Part02
import Fujii.HardyHigh.Row0069Part03
import Fujii.HardyHigh.Row0069Part04
import Fujii.HardyHigh.Row0069Part05
import Fujii.HardyHigh.Row0069Part06
import Fujii.HardyHigh.Row0069Part07
import Fujii.HardyHigh.Row0069Part08
import Fujii.HardyHigh.Row0069Part09
import Fujii.HardyHigh.Row0069Part10
import Fujii.HardyHigh.Row0069Part11
import Fujii.HardyHigh.Row0069Part12
import Fujii.HardyHigh.Row0069Part13
import Fujii.HardyHigh.Row0069Part14
import Fujii.HardyHigh.Row0069Part15
import Fujii.HardyHigh.Row0069Part16
import Fujii.HardyHigh.Row0069Part17
import Fujii.HardyHigh.Row0069Part18
import Fujii.HardyHigh.Row0069Part19
import Fujii.HardyHigh.Row0069Part20
import Fujii.HardyHigh.Row0069Part21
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
  ⟨highNodesPart00, Row0069Part00.lo⟩,
  ⟨highNodesPart01, Row0069Part01.lo⟩,
  ⟨highNodesPart02, Row0069Part02.lo⟩,
  ⟨highNodesPart03, Row0069Part03.lo⟩,
  ⟨highNodesPart04, Row0069Part04.lo⟩,
  ⟨highNodesPart05, Row0069Part05.lo⟩,
  ⟨highNodesPart06, Row0069Part06.lo⟩,
  ⟨highNodesPart07, Row0069Part07.lo⟩,
  ⟨highNodesPart08, Row0069Part08.lo⟩,
  ⟨highNodesPart09, Row0069Part09.lo⟩,
  ⟨highNodesPart10, Row0069Part10.lo⟩,
  ⟨highNodesPart11, Row0069Part11.lo⟩,
  ⟨highNodesPart12, Row0069Part12.lo⟩,
  ⟨highNodesPart13, Row0069Part13.lo⟩,
  ⟨highNodesPart14, Row0069Part14.lo⟩,
  ⟨highNodesPart15, Row0069Part15.lo⟩,
  ⟨highNodesPart16, Row0069Part16.lo⟩,
  ⟨highNodesPart17, Row0069Part17.lo⟩,
  ⟨highNodesPart18, Row0069Part18.lo⟩,
  ⟨highNodesPart19, Row0069Part19.lo⟩,
  ⟨highNodesPart20, Row0069Part20.lo⟩,
  ⟨highNodesPart21, Row0069Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x7e4c7c95e7f3c5808446eca92c363007224c04dda5011a0e461150ac68c5e983a8f4609b1032f60d785b592aa0d4e88697978ac1e0368fcbbb1bc8bfca8243f731fe4116bf40f0960d0b88f53582326d80a691446db6658d154d670bcc3315f47f059a3d3379d4701c279142afd26699c7498738ad88720f1987df739673f4af5b12ed243fc46153d68d5fc09118377e434d9764df880b99d436bb33e15a8a9dd74758054273eb85fbd882e9bdee9bda1f8d04d26b8fe03015da60f7d1395b4ad9c790313b61d688ff669ccf3f67cab4fa95987225b83dd0914850a37d7332876c17ae215fedb841f034f95f8d44d967082a1412506712fbf9f8619df6305df2334ddf9fec2be9dba3badfedf0f5268ed7500689d6e7b4ce82991ed3001e574c45cfbdeda1954a06961bd7951cdcd52421c666204c02dcef7b7bf331a51f162fdfc8542487238db24c77a32e9db850539298c8ee2861bbee35142e8b39bd107edfbf8ebf82715a1950fb68adf8c58cfec40d866978fd6837753abcbd01c41da42350b19aa4f7741b75e5fa9770d317533f8543662369906d0297fd73fe6378b4f61e8951fa38c10b3b2ff4f147a35a4d89 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0069Part00.lo_sum,
    Row0069Part01.lo_sum,
    Row0069Part02.lo_sum,
    Row0069Part03.lo_sum,
    Row0069Part04.lo_sum,
    Row0069Part05.lo_sum,
    Row0069Part06.lo_sum,
    Row0069Part07.lo_sum,
    Row0069Part08.lo_sum,
    Row0069Part09.lo_sum,
    Row0069Part10.lo_sum,
    Row0069Part11.lo_sum,
    Row0069Part12.lo_sum,
    Row0069Part13.lo_sum,
    Row0069Part14.lo_sum,
    Row0069Part15.lo_sum,
    Row0069Part16.lo_sum,
    Row0069Part17.lo_sum,
    Row0069Part18.lo_sum,
    Row0069Part19.lo_sum,
    Row0069Part20.lo_sum,
    Row0069Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0069Part00.hi⟩,
  ⟨highNodesPart01, Row0069Part01.hi⟩,
  ⟨highNodesPart02, Row0069Part02.hi⟩,
  ⟨highNodesPart03, Row0069Part03.hi⟩,
  ⟨highNodesPart04, Row0069Part04.hi⟩,
  ⟨highNodesPart05, Row0069Part05.hi⟩,
  ⟨highNodesPart06, Row0069Part06.hi⟩,
  ⟨highNodesPart07, Row0069Part07.hi⟩,
  ⟨highNodesPart08, Row0069Part08.hi⟩,
  ⟨highNodesPart09, Row0069Part09.hi⟩,
  ⟨highNodesPart10, Row0069Part10.hi⟩,
  ⟨highNodesPart11, Row0069Part11.hi⟩,
  ⟨highNodesPart12, Row0069Part12.hi⟩,
  ⟨highNodesPart13, Row0069Part13.hi⟩,
  ⟨highNodesPart14, Row0069Part14.hi⟩,
  ⟨highNodesPart15, Row0069Part15.hi⟩,
  ⟨highNodesPart16, Row0069Part16.hi⟩,
  ⟨highNodesPart17, Row0069Part17.hi⟩,
  ⟨highNodesPart18, Row0069Part18.hi⟩,
  ⟨highNodesPart19, Row0069Part19.hi⟩,
  ⟨highNodesPart20, Row0069Part20.hi⟩,
  ⟨highNodesPart21, Row0069Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x7e4c7c95e7f3c5808446eca92c363007224c04dda5011a0e461150ac68c5e983a8f4609b1032f60d785b592aa0d4e88697978ac1e0368fcbbb1bc8bfca8243f731fe4116bf40f0960d0b88f53582326d80a691446db6658d154d670bcc3315f47f059a3d3379d4701c279142afd26699c7498738ad88720f1987df739673f4af5b12ed243fc46153d68d5fc09118377e434d9764df880b99d436bb33e15a8a9dd74758054273eb85fbd882e9bdee9bda1f8d04d26b8fe03015da60f7d1395b4ad9c790313b61d688ff669ccf3f67cab4fa95987225b83dd0914850a37d7332876c17ae215fedb841f034f95f8d44d967082a1412506712fbf9f8619df6305df2334ddf9fec2be9dba3badfedf0f5268ed7500689d6e7b4ce82991ed3001e574c45cfbdeda1954a06961bd7951cdcd52421c666204c02dcef7b7bf331a51f162fdfc8542487238db24c77a32e9db850539298c8ee2861bbee35142e8b39bd107edfbf8ebf82715a1950fb68adf8c58cfec40d866978fd6837753abcbd01c41da42350b19aa4f7741b75e5fa9770d317533f8543662369906d0297fd73fe6378b4f61e8951fa38c10b3b2ff4f147a35a4d8e (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0069Part00.hi_sum,
    Row0069Part01.hi_sum,
    Row0069Part02.hi_sum,
    Row0069Part03.hi_sum,
    Row0069Part04.hi_sum,
    Row0069Part05.hi_sum,
    Row0069Part06.hi_sum,
    Row0069Part07.hi_sum,
    Row0069Part08.hi_sum,
    Row0069Part09.hi_sum,
    Row0069Part10.hi_sum,
    Row0069Part11.hi_sum,
    Row0069Part12.hi_sum,
    Row0069Part13.hi_sum,
    Row0069Part14.hi_sum,
    Row0069Part15.hi_sum,
    Row0069Part16.hi_sum,
    Row0069Part17.hi_sum,
    Row0069Part18.hi_sum,
    Row0069Part19.hi_sum,
    Row0069Part20.hi_sum,
    Row0069Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (68 : Fin 1000) = true := by
  have hlo : (rowAt (68 : Fin 1000).val).lo = 0x7e4c7c95e7f3c5808446eca92c363007224c04dda5011a0e461150ac68c5e983a8f4609b1032f60d785b592aa0d4e88697978ac1e0368fcbbb1bc8bfca8243f731fe4116bf40f0960d0b88f53582326d80a691446db6658d154d670bcc3315f47f059a3d3379d4701c279142afd26699c7498738ad88720f1987df739673f4af5b12ed243fc46153d68d5fc09118377e434d9764df880b99d436bb33e15a8a9dd74758054273eb85fbd882e9bdee9bda1f8d04d26b8fe03015da60f7d1395b4ad9c790313b61d688ff669ccf3f67cab4fa95987225b83dd0914850a37d7332876c17ae215fedb841f034f95f8d44d967082a1412506712fbf9f8619df6305df2334ddf9fec2be9dba3badfedf0f5268ed7500689d6e7b4ce82991ed3001e574c45cfbdeda1954a06961bd7951cdcd52421c666204c02dcef7b7bf331a51f162fdfc8542487238db24c77a32e9db850539298c8ee2861bbee35142e8b39bd107edfbf8ebf82715a1950fb68adf8c58cfec40d866978fd6837753abcbd01c41da42350b19aa4f7741b75e5fa9770d317533f8543662369906d0297fd73fe6378b4f61e8951fa38c10b3b2ff4f147a35a4d89 := by decide +kernel
  have hden : bracketDen (focusAt (68 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x7e4c7c95e7f3c5808446eca92c363007224c04dda5011a0e461150ac68c5e983a8f4609b1032f60d785b592aa0d4e88697978ac1e0368fcbbb1bc8bfca8243f731fe4116bf40f0960d0b88f53582326d80a691446db6658d154d670bcc3315f47f059a3d3379d4701c279142afd26699c7498738ad88720f1987df739673f4af5b12ed243fc46153d68d5fc09118377e434d9764df880b99d436bb33e15a8a9dd74758054273eb85fbd882e9bdee9bda1f8d04d26b8fe03015da60f7d1395b4ad9c790313b61d688ff669ccf3f67cab4fa95987225b83dd0914850a37d7332876c17ae215fedb841f034f95f8d44d967082a1412506712fbf9f8619df6305df2334ddf9fec2be9dba3badfedf0f5268ed7500689d6e7b4ce82991ed3001e574c45cfbdeda1954a06961bd7951cdcd52421c666204c02dcef7b7bf331a51f162fdfc8542487238db24c77a32e9db850539298c8ee2861bbee35142e8b39bd107edfbf8ebf82715a1950fb68adf8c58cfec40d866978fd6837753abcbd01c41da42350b19aa4f7741b75e5fa9770d317533f8543662369906d0297fd73fe6378b4f61e8951fa38c10b3b2ff4f147a35a4d89 : ℤ) + 5 = 0x7e4c7c95e7f3c5808446eca92c363007224c04dda5011a0e461150ac68c5e983a8f4609b1032f60d785b592aa0d4e88697978ac1e0368fcbbb1bc8bfca8243f731fe4116bf40f0960d0b88f53582326d80a691446db6658d154d670bcc3315f47f059a3d3379d4701c279142afd26699c7498738ad88720f1987df739673f4af5b12ed243fc46153d68d5fc09118377e434d9764df880b99d436bb33e15a8a9dd74758054273eb85fbd882e9bdee9bda1f8d04d26b8fe03015da60f7d1395b4ad9c790313b61d688ff669ccf3f67cab4fa95987225b83dd0914850a37d7332876c17ae215fedb841f034f95f8d44d967082a1412506712fbf9f8619df6305df2334ddf9fec2be9dba3badfedf0f5268ed7500689d6e7b4ce82991ed3001e574c45cfbdeda1954a06961bd7951cdcd52421c666204c02dcef7b7bf331a51f162fdfc8542487238db24c77a32e9db850539298c8ee2861bbee35142e8b39bd107edfbf8ebf82715a1950fb68adf8c58cfec40d866978fd6837753abcbd01c41da42350b19aa4f7741b75e5fa9770d317533f8543662369906d0297fd73fe6378b4f61e8951fa38c10b3b2ff4f147a35a4d8e by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0069 :
    betaHardy (catalogLo (68 : Fin 1000)) * betaHardy (catalogHi (68 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
