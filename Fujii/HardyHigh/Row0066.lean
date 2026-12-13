import Fujii.HardyHigh.Row0066Part00
import Fujii.HardyHigh.Row0066Part01
import Fujii.HardyHigh.Row0066Part02
import Fujii.HardyHigh.Row0066Part03
import Fujii.HardyHigh.Row0066Part04
import Fujii.HardyHigh.Row0066Part05
import Fujii.HardyHigh.Row0066Part06
import Fujii.HardyHigh.Row0066Part07
import Fujii.HardyHigh.Row0066Part08
import Fujii.HardyHigh.Row0066Part09
import Fujii.HardyHigh.Row0066Part10
import Fujii.HardyHigh.Row0066Part11
import Fujii.HardyHigh.Row0066Part12
import Fujii.HardyHigh.Row0066Part13
import Fujii.HardyHigh.Row0066Part14
import Fujii.HardyHigh.Row0066Part15
import Fujii.HardyHigh.Row0066Part16
import Fujii.HardyHigh.Row0066Part17
import Fujii.HardyHigh.Row0066Part18
import Fujii.HardyHigh.Row0066Part19
import Fujii.HardyHigh.Row0066Part20
import Fujii.HardyHigh.Row0066Part21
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
  ⟨highNodesPart00, Row0066Part00.lo⟩,
  ⟨highNodesPart01, Row0066Part01.lo⟩,
  ⟨highNodesPart02, Row0066Part02.lo⟩,
  ⟨highNodesPart03, Row0066Part03.lo⟩,
  ⟨highNodesPart04, Row0066Part04.lo⟩,
  ⟨highNodesPart05, Row0066Part05.lo⟩,
  ⟨highNodesPart06, Row0066Part06.lo⟩,
  ⟨highNodesPart07, Row0066Part07.lo⟩,
  ⟨highNodesPart08, Row0066Part08.lo⟩,
  ⟨highNodesPart09, Row0066Part09.lo⟩,
  ⟨highNodesPart10, Row0066Part10.lo⟩,
  ⟨highNodesPart11, Row0066Part11.lo⟩,
  ⟨highNodesPart12, Row0066Part12.lo⟩,
  ⟨highNodesPart13, Row0066Part13.lo⟩,
  ⟨highNodesPart14, Row0066Part14.lo⟩,
  ⟨highNodesPart15, Row0066Part15.lo⟩,
  ⟨highNodesPart16, Row0066Part16.lo⟩,
  ⟨highNodesPart17, Row0066Part17.lo⟩,
  ⟨highNodesPart18, Row0066Part18.lo⟩,
  ⟨highNodesPart19, Row0066Part19.lo⟩,
  ⟨highNodesPart20, Row0066Part20.lo⟩,
  ⟨highNodesPart21, Row0066Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x7a728cd43552bbb428b52752cf303abdbf2f5515dd3ea6d3ca935739dad8a95f248402571743909d9310f300fd5361ee9726790fd978b63e265efe4081d396bd3c2545ccd0d62ea6a426f23fde8670dae1f6fa51138a61c23798ac42cd2b0e0c380540cf6a26dceba3de54ecbc4c1d6c21b9f112d7d020834185e5235e61b12bec4293be8c7bcfb80be49b4a905c422d14b06b7b8d7bac00276e57d3f286a7ca12752169bd600869c42f2b8b0d49d11077abdf9a5aff371a382ee4286125d9b9c8345c431766a34aa2803dec32587242749d056fa1bd96c53d832a3c7727907911883e25d2510f7096a66ed23a8e3e8ddc53770474bd763c28b97b562ff2bea857145de16a00cf43a63cfd8f9cc0bcad04b012acf8ad8b41a86a81b8306e5a4ea359ded2d3a3a14b4e7fbb80371d4c3a2376610d67decf4083d514a4fb842d2eb2d5923de5181706c92f5e1744f351e41847aa925e89a9697f5ae0e824b68b5ce129b92555d9e6563a421b2a0b5a798617bd48e02be008a44675f59e49b2057261de7a10a545e41c14d375413b1629afff6f4637e9d562a78a987be5f56e00fd9888ec6f362ceed80ad4a4ea4e2c700b92 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0066Part00.lo_sum,
    Row0066Part01.lo_sum,
    Row0066Part02.lo_sum,
    Row0066Part03.lo_sum,
    Row0066Part04.lo_sum,
    Row0066Part05.lo_sum,
    Row0066Part06.lo_sum,
    Row0066Part07.lo_sum,
    Row0066Part08.lo_sum,
    Row0066Part09.lo_sum,
    Row0066Part10.lo_sum,
    Row0066Part11.lo_sum,
    Row0066Part12.lo_sum,
    Row0066Part13.lo_sum,
    Row0066Part14.lo_sum,
    Row0066Part15.lo_sum,
    Row0066Part16.lo_sum,
    Row0066Part17.lo_sum,
    Row0066Part18.lo_sum,
    Row0066Part19.lo_sum,
    Row0066Part20.lo_sum,
    Row0066Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0066Part00.hi⟩,
  ⟨highNodesPart01, Row0066Part01.hi⟩,
  ⟨highNodesPart02, Row0066Part02.hi⟩,
  ⟨highNodesPart03, Row0066Part03.hi⟩,
  ⟨highNodesPart04, Row0066Part04.hi⟩,
  ⟨highNodesPart05, Row0066Part05.hi⟩,
  ⟨highNodesPart06, Row0066Part06.hi⟩,
  ⟨highNodesPart07, Row0066Part07.hi⟩,
  ⟨highNodesPart08, Row0066Part08.hi⟩,
  ⟨highNodesPart09, Row0066Part09.hi⟩,
  ⟨highNodesPart10, Row0066Part10.hi⟩,
  ⟨highNodesPart11, Row0066Part11.hi⟩,
  ⟨highNodesPart12, Row0066Part12.hi⟩,
  ⟨highNodesPart13, Row0066Part13.hi⟩,
  ⟨highNodesPart14, Row0066Part14.hi⟩,
  ⟨highNodesPart15, Row0066Part15.hi⟩,
  ⟨highNodesPart16, Row0066Part16.hi⟩,
  ⟨highNodesPart17, Row0066Part17.hi⟩,
  ⟨highNodesPart18, Row0066Part18.hi⟩,
  ⟨highNodesPart19, Row0066Part19.hi⟩,
  ⟨highNodesPart20, Row0066Part20.hi⟩,
  ⟨highNodesPart21, Row0066Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x7a728cd43552bbb428b52752cf303abdbf2f5515dd3ea6d3ca935739dad8a95f248402571743909d9310f300fd5361ee9726790fd978b63e265efe4081d396bd3c2545ccd0d62ea6a426f23fde8670dae1f6fa51138a61c23798ac42cd2b0e0c380540cf6a26dceba3de54ecbc4c1d6c21b9f112d7d020834185e5235e61b12bec4293be8c7bcfb80be49b4a905c422d14b06b7b8d7bac00276e57d3f286a7ca12752169bd600869c42f2b8b0d49d11077abdf9a5aff371a382ee4286125d9b9c8345c431766a34aa2803dec32587242749d056fa1bd96c53d832a3c7727907911883e25d2510f7096a66ed23a8e3e8ddc53770474bd763c28b97b562ff2bea857145de16a00cf43a63cfd8f9cc0bcad04b012acf8ad8b41a86a81b8306e5a4ea359ded2d3a3a14b4e7fbb80371d4c3a2376610d67decf4083d514a4fb842d2eb2d5923de5181706c92f5e1744f351e41847aa925e89a9697f5ae0e824b68b5ce129b92555d9e6563a421b2a0b5a798617bd48e02be008a44675f59e49b2057261de7a10a545e41c14d375413b1629afff6f4637e9d562a78a987be5f56e00fd9888ec6f362ceed80ad4a4ea4e2c700b97 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0066Part00.hi_sum,
    Row0066Part01.hi_sum,
    Row0066Part02.hi_sum,
    Row0066Part03.hi_sum,
    Row0066Part04.hi_sum,
    Row0066Part05.hi_sum,
    Row0066Part06.hi_sum,
    Row0066Part07.hi_sum,
    Row0066Part08.hi_sum,
    Row0066Part09.hi_sum,
    Row0066Part10.hi_sum,
    Row0066Part11.hi_sum,
    Row0066Part12.hi_sum,
    Row0066Part13.hi_sum,
    Row0066Part14.hi_sum,
    Row0066Part15.hi_sum,
    Row0066Part16.hi_sum,
    Row0066Part17.hi_sum,
    Row0066Part18.hi_sum,
    Row0066Part19.hi_sum,
    Row0066Part20.hi_sum,
    Row0066Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (65 : Fin 1000) = true := by
  have hlo : (rowAt (65 : Fin 1000).val).lo = 0x7a728cd43552bbb428b52752cf303abdbf2f5515dd3ea6d3ca935739dad8a95f248402571743909d9310f300fd5361ee9726790fd978b63e265efe4081d396bd3c2545ccd0d62ea6a426f23fde8670dae1f6fa51138a61c23798ac42cd2b0e0c380540cf6a26dceba3de54ecbc4c1d6c21b9f112d7d020834185e5235e61b12bec4293be8c7bcfb80be49b4a905c422d14b06b7b8d7bac00276e57d3f286a7ca12752169bd600869c42f2b8b0d49d11077abdf9a5aff371a382ee4286125d9b9c8345c431766a34aa2803dec32587242749d056fa1bd96c53d832a3c7727907911883e25d2510f7096a66ed23a8e3e8ddc53770474bd763c28b97b562ff2bea857145de16a00cf43a63cfd8f9cc0bcad04b012acf8ad8b41a86a81b8306e5a4ea359ded2d3a3a14b4e7fbb80371d4c3a2376610d67decf4083d514a4fb842d2eb2d5923de5181706c92f5e1744f351e41847aa925e89a9697f5ae0e824b68b5ce129b92555d9e6563a421b2a0b5a798617bd48e02be008a44675f59e49b2057261de7a10a545e41c14d375413b1629afff6f4637e9d562a78a987be5f56e00fd9888ec6f362ceed80ad4a4ea4e2c700b92 := by decide +kernel
  have hden : bracketDen (focusAt (65 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x7a728cd43552bbb428b52752cf303abdbf2f5515dd3ea6d3ca935739dad8a95f248402571743909d9310f300fd5361ee9726790fd978b63e265efe4081d396bd3c2545ccd0d62ea6a426f23fde8670dae1f6fa51138a61c23798ac42cd2b0e0c380540cf6a26dceba3de54ecbc4c1d6c21b9f112d7d020834185e5235e61b12bec4293be8c7bcfb80be49b4a905c422d14b06b7b8d7bac00276e57d3f286a7ca12752169bd600869c42f2b8b0d49d11077abdf9a5aff371a382ee4286125d9b9c8345c431766a34aa2803dec32587242749d056fa1bd96c53d832a3c7727907911883e25d2510f7096a66ed23a8e3e8ddc53770474bd763c28b97b562ff2bea857145de16a00cf43a63cfd8f9cc0bcad04b012acf8ad8b41a86a81b8306e5a4ea359ded2d3a3a14b4e7fbb80371d4c3a2376610d67decf4083d514a4fb842d2eb2d5923de5181706c92f5e1744f351e41847aa925e89a9697f5ae0e824b68b5ce129b92555d9e6563a421b2a0b5a798617bd48e02be008a44675f59e49b2057261de7a10a545e41c14d375413b1629afff6f4637e9d562a78a987be5f56e00fd9888ec6f362ceed80ad4a4ea4e2c700b92 : ℤ) + 5 = 0x7a728cd43552bbb428b52752cf303abdbf2f5515dd3ea6d3ca935739dad8a95f248402571743909d9310f300fd5361ee9726790fd978b63e265efe4081d396bd3c2545ccd0d62ea6a426f23fde8670dae1f6fa51138a61c23798ac42cd2b0e0c380540cf6a26dceba3de54ecbc4c1d6c21b9f112d7d020834185e5235e61b12bec4293be8c7bcfb80be49b4a905c422d14b06b7b8d7bac00276e57d3f286a7ca12752169bd600869c42f2b8b0d49d11077abdf9a5aff371a382ee4286125d9b9c8345c431766a34aa2803dec32587242749d056fa1bd96c53d832a3c7727907911883e25d2510f7096a66ed23a8e3e8ddc53770474bd763c28b97b562ff2bea857145de16a00cf43a63cfd8f9cc0bcad04b012acf8ad8b41a86a81b8306e5a4ea359ded2d3a3a14b4e7fbb80371d4c3a2376610d67decf4083d514a4fb842d2eb2d5923de5181706c92f5e1744f351e41847aa925e89a9697f5ae0e824b68b5ce129b92555d9e6563a421b2a0b5a798617bd48e02be008a44675f59e49b2057261de7a10a545e41c14d375413b1629afff6f4637e9d562a78a987be5f56e00fd9888ec6f362ceed80ad4a4ea4e2c700b97 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0066 :
    betaHardy (catalogLo (65 : Fin 1000)) * betaHardy (catalogHi (65 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
