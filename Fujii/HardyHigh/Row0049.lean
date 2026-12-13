import Fujii.HardyHigh.Row0049Part00
import Fujii.HardyHigh.Row0049Part01
import Fujii.HardyHigh.Row0049Part02
import Fujii.HardyHigh.Row0049Part03
import Fujii.HardyHigh.Row0049Part04
import Fujii.HardyHigh.Row0049Part05
import Fujii.HardyHigh.Row0049Part06
import Fujii.HardyHigh.Row0049Part07
import Fujii.HardyHigh.Row0049Part08
import Fujii.HardyHigh.Row0049Part09
import Fujii.HardyHigh.Row0049Part10
import Fujii.HardyHigh.Row0049Part11
import Fujii.HardyHigh.Row0049Part12
import Fujii.HardyHigh.Row0049Part13
import Fujii.HardyHigh.Row0049Part14
import Fujii.HardyHigh.Row0049Part15
import Fujii.HardyHigh.Row0049Part16
import Fujii.HardyHigh.Row0049Part17
import Fujii.HardyHigh.Row0049Part18
import Fujii.HardyHigh.Row0049Part19
import Fujii.HardyHigh.Row0049Part20
import Fujii.HardyHigh.Row0049Part21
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
  ⟨highNodesPart00, Row0049Part00.lo⟩,
  ⟨highNodesPart01, Row0049Part01.lo⟩,
  ⟨highNodesPart02, Row0049Part02.lo⟩,
  ⟨highNodesPart03, Row0049Part03.lo⟩,
  ⟨highNodesPart04, Row0049Part04.lo⟩,
  ⟨highNodesPart05, Row0049Part05.lo⟩,
  ⟨highNodesPart06, Row0049Part06.lo⟩,
  ⟨highNodesPart07, Row0049Part07.lo⟩,
  ⟨highNodesPart08, Row0049Part08.lo⟩,
  ⟨highNodesPart09, Row0049Part09.lo⟩,
  ⟨highNodesPart10, Row0049Part10.lo⟩,
  ⟨highNodesPart11, Row0049Part11.lo⟩,
  ⟨highNodesPart12, Row0049Part12.lo⟩,
  ⟨highNodesPart13, Row0049Part13.lo⟩,
  ⟨highNodesPart14, Row0049Part14.lo⟩,
  ⟨highNodesPart15, Row0049Part15.lo⟩,
  ⟨highNodesPart16, Row0049Part16.lo⟩,
  ⟨highNodesPart17, Row0049Part17.lo⟩,
  ⟨highNodesPart18, Row0049Part18.lo⟩,
  ⟨highNodesPart19, Row0049Part19.lo⟩,
  ⟨highNodesPart20, Row0049Part20.lo⟩,
  ⟨highNodesPart21, Row0049Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x60f634b236cd2db535a91950b83a8b7968f1f1f09717d13cdfc319e5db213fade6860f61f61a9fca026029af75fda224ae58432f9d4dbd179cd6f5a9f80990c512af6db771f9950673383c4d9ff1dc28fee4ff82f61938e1f0b370ca910f0250341189d3f820a04fad8225214c2bed4f5637b10550485b0c1975f463359ff01565e507bc9e037ad0098118fa963cb65ae3c6d9b155320cf899de6c2c502fa2fd4a5541a553da513e4e490c67736c5c2446f4da93465e7fa5d368c00f08de293ef8f66b2f9bdc1df544389a2c332fe84c588a6f21c9e00689d26e6634a1a8bb484074408aa95f27d43649d43db7ed2b8f6dd356e4ae753e4b2095f44198cd0c88f381f931e6421260d8103d41ee80df87579be69688fb0093898c50b8f8fd31588f763e8855a40be38120f979ad00f00dbf41091bee09903e0efbd52629e4d84b5c030b05e18ce9cbef1443cb8110413981840cbf7a49aead96146d85c3fa4296fa09e4992260b55286ae73f9b0271b50ca982a770c74ce34ac2068c4e269894fdda3687f2187c3851ffc654408079b7725818acb547659cf975500a298d9f530af9c00e699134c7aba75bce7dd44cd6221 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0049Part00.lo_sum,
    Row0049Part01.lo_sum,
    Row0049Part02.lo_sum,
    Row0049Part03.lo_sum,
    Row0049Part04.lo_sum,
    Row0049Part05.lo_sum,
    Row0049Part06.lo_sum,
    Row0049Part07.lo_sum,
    Row0049Part08.lo_sum,
    Row0049Part09.lo_sum,
    Row0049Part10.lo_sum,
    Row0049Part11.lo_sum,
    Row0049Part12.lo_sum,
    Row0049Part13.lo_sum,
    Row0049Part14.lo_sum,
    Row0049Part15.lo_sum,
    Row0049Part16.lo_sum,
    Row0049Part17.lo_sum,
    Row0049Part18.lo_sum,
    Row0049Part19.lo_sum,
    Row0049Part20.lo_sum,
    Row0049Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0049Part00.hi⟩,
  ⟨highNodesPart01, Row0049Part01.hi⟩,
  ⟨highNodesPart02, Row0049Part02.hi⟩,
  ⟨highNodesPart03, Row0049Part03.hi⟩,
  ⟨highNodesPart04, Row0049Part04.hi⟩,
  ⟨highNodesPart05, Row0049Part05.hi⟩,
  ⟨highNodesPart06, Row0049Part06.hi⟩,
  ⟨highNodesPart07, Row0049Part07.hi⟩,
  ⟨highNodesPart08, Row0049Part08.hi⟩,
  ⟨highNodesPart09, Row0049Part09.hi⟩,
  ⟨highNodesPart10, Row0049Part10.hi⟩,
  ⟨highNodesPart11, Row0049Part11.hi⟩,
  ⟨highNodesPart12, Row0049Part12.hi⟩,
  ⟨highNodesPart13, Row0049Part13.hi⟩,
  ⟨highNodesPart14, Row0049Part14.hi⟩,
  ⟨highNodesPart15, Row0049Part15.hi⟩,
  ⟨highNodesPart16, Row0049Part16.hi⟩,
  ⟨highNodesPart17, Row0049Part17.hi⟩,
  ⟨highNodesPart18, Row0049Part18.hi⟩,
  ⟨highNodesPart19, Row0049Part19.hi⟩,
  ⟨highNodesPart20, Row0049Part20.hi⟩,
  ⟨highNodesPart21, Row0049Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x60f634b236cd2db535a91950b83a8b7968f1f1f09717d13cdfc319e5db213fade6860f61f61a9fca026029af75fda224ae58432f9d4dbd179cd6f5a9f80990c512af6db771f9950673383c4d9ff1dc28fee4ff82f61938e1f0b370ca910f0250341189d3f820a04fad8225214c2bed4f5637b10550485b0c1975f463359ff01565e507bc9e037ad0098118fa963cb65ae3c6d9b155320cf899de6c2c502fa2fd4a5541a553da513e4e490c67736c5c2446f4da93465e7fa5d368c00f08de293ef8f66b2f9bdc1df544389a2c332fe84c588a6f21c9e00689d26e6634a1a8bb484074408aa95f27d43649d43db7ed2b8f6dd356e4ae753e4b2095f44198cd0c88f381f931e6421260d8103d41ee80df87579be69688fb0093898c50b8f8fd31588f763e8855a40be38120f979ad00f00dbf41091bee09903e0efbd52629e4d84b5c030b05e18ce9cbef1443cb8110413981840cbf7a49aead96146d85c3fa4296fa09e4992260b55286ae73f9b0271b50ca982a770c74ce34ac2068c4e269894fdda3687f2187c3851ffc654408079b7725818acb547659cf975500a298d9f530af9c00e699134c7aba75bce7dd44cd6226 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0049Part00.hi_sum,
    Row0049Part01.hi_sum,
    Row0049Part02.hi_sum,
    Row0049Part03.hi_sum,
    Row0049Part04.hi_sum,
    Row0049Part05.hi_sum,
    Row0049Part06.hi_sum,
    Row0049Part07.hi_sum,
    Row0049Part08.hi_sum,
    Row0049Part09.hi_sum,
    Row0049Part10.hi_sum,
    Row0049Part11.hi_sum,
    Row0049Part12.hi_sum,
    Row0049Part13.hi_sum,
    Row0049Part14.hi_sum,
    Row0049Part15.hi_sum,
    Row0049Part16.hi_sum,
    Row0049Part17.hi_sum,
    Row0049Part18.hi_sum,
    Row0049Part19.hi_sum,
    Row0049Part20.hi_sum,
    Row0049Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (48 : Fin 1000) = true := by
  have hlo : (rowAt (48 : Fin 1000).val).lo = 0x60f634b236cd2db535a91950b83a8b7968f1f1f09717d13cdfc319e5db213fade6860f61f61a9fca026029af75fda224ae58432f9d4dbd179cd6f5a9f80990c512af6db771f9950673383c4d9ff1dc28fee4ff82f61938e1f0b370ca910f0250341189d3f820a04fad8225214c2bed4f5637b10550485b0c1975f463359ff01565e507bc9e037ad0098118fa963cb65ae3c6d9b155320cf899de6c2c502fa2fd4a5541a553da513e4e490c67736c5c2446f4da93465e7fa5d368c00f08de293ef8f66b2f9bdc1df544389a2c332fe84c588a6f21c9e00689d26e6634a1a8bb484074408aa95f27d43649d43db7ed2b8f6dd356e4ae753e4b2095f44198cd0c88f381f931e6421260d8103d41ee80df87579be69688fb0093898c50b8f8fd31588f763e8855a40be38120f979ad00f00dbf41091bee09903e0efbd52629e4d84b5c030b05e18ce9cbef1443cb8110413981840cbf7a49aead96146d85c3fa4296fa09e4992260b55286ae73f9b0271b50ca982a770c74ce34ac2068c4e269894fdda3687f2187c3851ffc654408079b7725818acb547659cf975500a298d9f530af9c00e699134c7aba75bce7dd44cd6221 := by decide +kernel
  have hden : bracketDen (focusAt (48 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x60f634b236cd2db535a91950b83a8b7968f1f1f09717d13cdfc319e5db213fade6860f61f61a9fca026029af75fda224ae58432f9d4dbd179cd6f5a9f80990c512af6db771f9950673383c4d9ff1dc28fee4ff82f61938e1f0b370ca910f0250341189d3f820a04fad8225214c2bed4f5637b10550485b0c1975f463359ff01565e507bc9e037ad0098118fa963cb65ae3c6d9b155320cf899de6c2c502fa2fd4a5541a553da513e4e490c67736c5c2446f4da93465e7fa5d368c00f08de293ef8f66b2f9bdc1df544389a2c332fe84c588a6f21c9e00689d26e6634a1a8bb484074408aa95f27d43649d43db7ed2b8f6dd356e4ae753e4b2095f44198cd0c88f381f931e6421260d8103d41ee80df87579be69688fb0093898c50b8f8fd31588f763e8855a40be38120f979ad00f00dbf41091bee09903e0efbd52629e4d84b5c030b05e18ce9cbef1443cb8110413981840cbf7a49aead96146d85c3fa4296fa09e4992260b55286ae73f9b0271b50ca982a770c74ce34ac2068c4e269894fdda3687f2187c3851ffc654408079b7725818acb547659cf975500a298d9f530af9c00e699134c7aba75bce7dd44cd6221 : ℤ) + 5 = 0x60f634b236cd2db535a91950b83a8b7968f1f1f09717d13cdfc319e5db213fade6860f61f61a9fca026029af75fda224ae58432f9d4dbd179cd6f5a9f80990c512af6db771f9950673383c4d9ff1dc28fee4ff82f61938e1f0b370ca910f0250341189d3f820a04fad8225214c2bed4f5637b10550485b0c1975f463359ff01565e507bc9e037ad0098118fa963cb65ae3c6d9b155320cf899de6c2c502fa2fd4a5541a553da513e4e490c67736c5c2446f4da93465e7fa5d368c00f08de293ef8f66b2f9bdc1df544389a2c332fe84c588a6f21c9e00689d26e6634a1a8bb484074408aa95f27d43649d43db7ed2b8f6dd356e4ae753e4b2095f44198cd0c88f381f931e6421260d8103d41ee80df87579be69688fb0093898c50b8f8fd31588f763e8855a40be38120f979ad00f00dbf41091bee09903e0efbd52629e4d84b5c030b05e18ce9cbef1443cb8110413981840cbf7a49aead96146d85c3fa4296fa09e4992260b55286ae73f9b0271b50ca982a770c74ce34ac2068c4e269894fdda3687f2187c3851ffc654408079b7725818acb547659cf975500a298d9f530af9c00e699134c7aba75bce7dd44cd6226 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0049 :
    betaHardy (catalogLo (48 : Fin 1000)) * betaHardy (catalogHi (48 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
