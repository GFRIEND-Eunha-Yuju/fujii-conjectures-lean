import Fujii.HardyHigh.Row0059Part00
import Fujii.HardyHigh.Row0059Part01
import Fujii.HardyHigh.Row0059Part02
import Fujii.HardyHigh.Row0059Part03
import Fujii.HardyHigh.Row0059Part04
import Fujii.HardyHigh.Row0059Part05
import Fujii.HardyHigh.Row0059Part06
import Fujii.HardyHigh.Row0059Part07
import Fujii.HardyHigh.Row0059Part08
import Fujii.HardyHigh.Row0059Part09
import Fujii.HardyHigh.Row0059Part10
import Fujii.HardyHigh.Row0059Part11
import Fujii.HardyHigh.Row0059Part12
import Fujii.HardyHigh.Row0059Part13
import Fujii.HardyHigh.Row0059Part14
import Fujii.HardyHigh.Row0059Part15
import Fujii.HardyHigh.Row0059Part16
import Fujii.HardyHigh.Row0059Part17
import Fujii.HardyHigh.Row0059Part18
import Fujii.HardyHigh.Row0059Part19
import Fujii.HardyHigh.Row0059Part20
import Fujii.HardyHigh.Row0059Part21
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
  ⟨highNodesPart00, Row0059Part00.lo⟩,
  ⟨highNodesPart01, Row0059Part01.lo⟩,
  ⟨highNodesPart02, Row0059Part02.lo⟩,
  ⟨highNodesPart03, Row0059Part03.lo⟩,
  ⟨highNodesPart04, Row0059Part04.lo⟩,
  ⟨highNodesPart05, Row0059Part05.lo⟩,
  ⟨highNodesPart06, Row0059Part06.lo⟩,
  ⟨highNodesPart07, Row0059Part07.lo⟩,
  ⟨highNodesPart08, Row0059Part08.lo⟩,
  ⟨highNodesPart09, Row0059Part09.lo⟩,
  ⟨highNodesPart10, Row0059Part10.lo⟩,
  ⟨highNodesPart11, Row0059Part11.lo⟩,
  ⟨highNodesPart12, Row0059Part12.lo⟩,
  ⟨highNodesPart13, Row0059Part13.lo⟩,
  ⟨highNodesPart14, Row0059Part14.lo⟩,
  ⟨highNodesPart15, Row0059Part15.lo⟩,
  ⟨highNodesPart16, Row0059Part16.lo⟩,
  ⟨highNodesPart17, Row0059Part17.lo⟩,
  ⟨highNodesPart18, Row0059Part18.lo⟩,
  ⟨highNodesPart19, Row0059Part19.lo⟩,
  ⟨highNodesPart20, Row0059Part20.lo⟩,
  ⟨highNodesPart21, Row0059Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x705e293cf67419ac55c73c150ded521fa5825595756c99273689ea8ee4333b438f7398a3449fc9b377dec0ed9c9320bd1209e215bac29ef039aee108dcfb1f01a7b09efa20de328aaae19f6019076f06a9120d405335e6dd1a59486054c2de28165f835d72fc6872a7ec51faff046aa39401cfbdb9478000c23e52cef8de75e259572b673a0a7420f1a98ea96df49ecb62152192a24029d901fd9941d1df5c8033675921e06dc385daf2d13e11a4c058982d084db95963476f8a97377af7b6a11c354a5d8e1b393eb7d581cc4a7cf4d50ed88bc1123f5f0db73c0cef838798668e2d7a946022a2c3ce05364e15867e3aaeb71d4c536703b87b68fd86f5545957cf7d14d298908f926208371c8ec90ff50e5b63f7d3d39b6c8430fa8b4efb3ef851a0ad09c7c83d2df6831013c353321cd1276ecf9442ac1fb6482bde1ad0404ec7bfc3621df7844befdf6a71e477c843ad95d70ea4e975ed1f3e9d1e10005953d3ed32e766252eca13a1ffea5b2c633180f65779a4b5254ba9d1c79b0587a660f79ed05eb4af5185a907ddd1936905eb8fe2e6c4ce5a877eccb82e3d11fce69e3ea80860ea205450483869aab0d9dca738 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0059Part00.lo_sum,
    Row0059Part01.lo_sum,
    Row0059Part02.lo_sum,
    Row0059Part03.lo_sum,
    Row0059Part04.lo_sum,
    Row0059Part05.lo_sum,
    Row0059Part06.lo_sum,
    Row0059Part07.lo_sum,
    Row0059Part08.lo_sum,
    Row0059Part09.lo_sum,
    Row0059Part10.lo_sum,
    Row0059Part11.lo_sum,
    Row0059Part12.lo_sum,
    Row0059Part13.lo_sum,
    Row0059Part14.lo_sum,
    Row0059Part15.lo_sum,
    Row0059Part16.lo_sum,
    Row0059Part17.lo_sum,
    Row0059Part18.lo_sum,
    Row0059Part19.lo_sum,
    Row0059Part20.lo_sum,
    Row0059Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0059Part00.hi⟩,
  ⟨highNodesPart01, Row0059Part01.hi⟩,
  ⟨highNodesPart02, Row0059Part02.hi⟩,
  ⟨highNodesPart03, Row0059Part03.hi⟩,
  ⟨highNodesPart04, Row0059Part04.hi⟩,
  ⟨highNodesPart05, Row0059Part05.hi⟩,
  ⟨highNodesPart06, Row0059Part06.hi⟩,
  ⟨highNodesPart07, Row0059Part07.hi⟩,
  ⟨highNodesPart08, Row0059Part08.hi⟩,
  ⟨highNodesPart09, Row0059Part09.hi⟩,
  ⟨highNodesPart10, Row0059Part10.hi⟩,
  ⟨highNodesPart11, Row0059Part11.hi⟩,
  ⟨highNodesPart12, Row0059Part12.hi⟩,
  ⟨highNodesPart13, Row0059Part13.hi⟩,
  ⟨highNodesPart14, Row0059Part14.hi⟩,
  ⟨highNodesPart15, Row0059Part15.hi⟩,
  ⟨highNodesPart16, Row0059Part16.hi⟩,
  ⟨highNodesPart17, Row0059Part17.hi⟩,
  ⟨highNodesPart18, Row0059Part18.hi⟩,
  ⟨highNodesPart19, Row0059Part19.hi⟩,
  ⟨highNodesPart20, Row0059Part20.hi⟩,
  ⟨highNodesPart21, Row0059Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x705e293cf67419ac55c73c150ded521fa5825595756c99273689ea8ee4333b438f7398a3449fc9b377dec0ed9c9320bd1209e215bac29ef039aee108dcfb1f01a7b09efa20de328aaae19f6019076f06a9120d405335e6dd1a59486054c2de28165f835d72fc6872a7ec51faff046aa39401cfbdb9478000c23e52cef8de75e259572b673a0a7420f1a98ea96df49ecb62152192a24029d901fd9941d1df5c8033675921e06dc385daf2d13e11a4c058982d084db95963476f8a97377af7b6a11c354a5d8e1b393eb7d581cc4a7cf4d50ed88bc1123f5f0db73c0cef838798668e2d7a946022a2c3ce05364e15867e3aaeb71d4c536703b87b68fd86f5545957cf7d14d298908f926208371c8ec90ff50e5b63f7d3d39b6c8430fa8b4efb3ef851a0ad09c7c83d2df6831013c353321cd1276ecf9442ac1fb6482bde1ad0404ec7bfc3621df7844befdf6a71e477c843ad95d70ea4e975ed1f3e9d1e10005953d3ed32e766252eca13a1ffea5b2c633180f65779a4b5254ba9d1c79b0587a660f79ed05eb4af5185a907ddd1936905eb8fe2e6c4ce5a877eccb82e3d11fce69e3ea80860ea205450483869aab0d9dca73d (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0059Part00.hi_sum,
    Row0059Part01.hi_sum,
    Row0059Part02.hi_sum,
    Row0059Part03.hi_sum,
    Row0059Part04.hi_sum,
    Row0059Part05.hi_sum,
    Row0059Part06.hi_sum,
    Row0059Part07.hi_sum,
    Row0059Part08.hi_sum,
    Row0059Part09.hi_sum,
    Row0059Part10.hi_sum,
    Row0059Part11.hi_sum,
    Row0059Part12.hi_sum,
    Row0059Part13.hi_sum,
    Row0059Part14.hi_sum,
    Row0059Part15.hi_sum,
    Row0059Part16.hi_sum,
    Row0059Part17.hi_sum,
    Row0059Part18.hi_sum,
    Row0059Part19.hi_sum,
    Row0059Part20.hi_sum,
    Row0059Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (58 : Fin 1000) = true := by
  have hlo : (rowAt (58 : Fin 1000).val).lo = 0x705e293cf67419ac55c73c150ded521fa5825595756c99273689ea8ee4333b438f7398a3449fc9b377dec0ed9c9320bd1209e215bac29ef039aee108dcfb1f01a7b09efa20de328aaae19f6019076f06a9120d405335e6dd1a59486054c2de28165f835d72fc6872a7ec51faff046aa39401cfbdb9478000c23e52cef8de75e259572b673a0a7420f1a98ea96df49ecb62152192a24029d901fd9941d1df5c8033675921e06dc385daf2d13e11a4c058982d084db95963476f8a97377af7b6a11c354a5d8e1b393eb7d581cc4a7cf4d50ed88bc1123f5f0db73c0cef838798668e2d7a946022a2c3ce05364e15867e3aaeb71d4c536703b87b68fd86f5545957cf7d14d298908f926208371c8ec90ff50e5b63f7d3d39b6c8430fa8b4efb3ef851a0ad09c7c83d2df6831013c353321cd1276ecf9442ac1fb6482bde1ad0404ec7bfc3621df7844befdf6a71e477c843ad95d70ea4e975ed1f3e9d1e10005953d3ed32e766252eca13a1ffea5b2c633180f65779a4b5254ba9d1c79b0587a660f79ed05eb4af5185a907ddd1936905eb8fe2e6c4ce5a877eccb82e3d11fce69e3ea80860ea205450483869aab0d9dca738 := by decide +kernel
  have hden : bracketDen (focusAt (58 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x705e293cf67419ac55c73c150ded521fa5825595756c99273689ea8ee4333b438f7398a3449fc9b377dec0ed9c9320bd1209e215bac29ef039aee108dcfb1f01a7b09efa20de328aaae19f6019076f06a9120d405335e6dd1a59486054c2de28165f835d72fc6872a7ec51faff046aa39401cfbdb9478000c23e52cef8de75e259572b673a0a7420f1a98ea96df49ecb62152192a24029d901fd9941d1df5c8033675921e06dc385daf2d13e11a4c058982d084db95963476f8a97377af7b6a11c354a5d8e1b393eb7d581cc4a7cf4d50ed88bc1123f5f0db73c0cef838798668e2d7a946022a2c3ce05364e15867e3aaeb71d4c536703b87b68fd86f5545957cf7d14d298908f926208371c8ec90ff50e5b63f7d3d39b6c8430fa8b4efb3ef851a0ad09c7c83d2df6831013c353321cd1276ecf9442ac1fb6482bde1ad0404ec7bfc3621df7844befdf6a71e477c843ad95d70ea4e975ed1f3e9d1e10005953d3ed32e766252eca13a1ffea5b2c633180f65779a4b5254ba9d1c79b0587a660f79ed05eb4af5185a907ddd1936905eb8fe2e6c4ce5a877eccb82e3d11fce69e3ea80860ea205450483869aab0d9dca738 : ℤ) + 5 = 0x705e293cf67419ac55c73c150ded521fa5825595756c99273689ea8ee4333b438f7398a3449fc9b377dec0ed9c9320bd1209e215bac29ef039aee108dcfb1f01a7b09efa20de328aaae19f6019076f06a9120d405335e6dd1a59486054c2de28165f835d72fc6872a7ec51faff046aa39401cfbdb9478000c23e52cef8de75e259572b673a0a7420f1a98ea96df49ecb62152192a24029d901fd9941d1df5c8033675921e06dc385daf2d13e11a4c058982d084db95963476f8a97377af7b6a11c354a5d8e1b393eb7d581cc4a7cf4d50ed88bc1123f5f0db73c0cef838798668e2d7a946022a2c3ce05364e15867e3aaeb71d4c536703b87b68fd86f5545957cf7d14d298908f926208371c8ec90ff50e5b63f7d3d39b6c8430fa8b4efb3ef851a0ad09c7c83d2df6831013c353321cd1276ecf9442ac1fb6482bde1ad0404ec7bfc3621df7844befdf6a71e477c843ad95d70ea4e975ed1f3e9d1e10005953d3ed32e766252eca13a1ffea5b2c633180f65779a4b5254ba9d1c79b0587a660f79ed05eb4af5185a907ddd1936905eb8fe2e6c4ce5a877eccb82e3d11fce69e3ea80860ea205450483869aab0d9dca73d by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0059 :
    betaHardy (catalogLo (58 : Fin 1000)) * betaHardy (catalogHi (58 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
