import Fujii.HardyHigh.Row0118Part00
import Fujii.HardyHigh.Row0118Part01
import Fujii.HardyHigh.Row0118Part02
import Fujii.HardyHigh.Row0118Part03
import Fujii.HardyHigh.Row0118Part04
import Fujii.HardyHigh.Row0118Part05
import Fujii.HardyHigh.Row0118Part06
import Fujii.HardyHigh.Row0118Part07
import Fujii.HardyHigh.Row0118Part08
import Fujii.HardyHigh.Row0118Part09
import Fujii.HardyHigh.Row0118Part10
import Fujii.HardyHigh.Row0118Part11
import Fujii.HardyHigh.Row0118Part12
import Fujii.HardyHigh.Row0118Part13
import Fujii.HardyHigh.Row0118Part14
import Fujii.HardyHigh.Row0118Part15
import Fujii.HardyHigh.Row0118Part16
import Fujii.HardyHigh.Row0118Part17
import Fujii.HardyHigh.Row0118Part18
import Fujii.HardyHigh.Row0118Part19
import Fujii.HardyHigh.Row0118Part20
import Fujii.HardyHigh.Row0118Part21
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
  ⟨highNodesPart00, Row0118Part00.lo⟩,
  ⟨highNodesPart01, Row0118Part01.lo⟩,
  ⟨highNodesPart02, Row0118Part02.lo⟩,
  ⟨highNodesPart03, Row0118Part03.lo⟩,
  ⟨highNodesPart04, Row0118Part04.lo⟩,
  ⟨highNodesPart05, Row0118Part05.lo⟩,
  ⟨highNodesPart06, Row0118Part06.lo⟩,
  ⟨highNodesPart07, Row0118Part07.lo⟩,
  ⟨highNodesPart08, Row0118Part08.lo⟩,
  ⟨highNodesPart09, Row0118Part09.lo⟩,
  ⟨highNodesPart10, Row0118Part10.lo⟩,
  ⟨highNodesPart11, Row0118Part11.lo⟩,
  ⟨highNodesPart12, Row0118Part12.lo⟩,
  ⟨highNodesPart13, Row0118Part13.lo⟩,
  ⟨highNodesPart14, Row0118Part14.lo⟩,
  ⟨highNodesPart15, Row0118Part15.lo⟩,
  ⟨highNodesPart16, Row0118Part16.lo⟩,
  ⟨highNodesPart17, Row0118Part17.lo⟩,
  ⟨highNodesPart18, Row0118Part18.lo⟩,
  ⟨highNodesPart19, Row0118Part19.lo⟩,
  ⟨highNodesPart20, Row0118Part20.lo⟩,
  ⟨highNodesPart21, Row0118Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xc1cc0cf8a653b7767bbc1085064b1c0e59890451d9ef17b39380b8b0302512ed82f6f63418188e7212e114138660d766555e28a44dbba431b514baff6eff636ddbcdfb2b5201f48b1a788047084859c5b8285436e8bc835e1a6fb842da3d7e69f6c9fc3f09e1b250e44348c1dd2bc2ce1f44a75625a08fc3c3c294d144ae68443f7bd0f1909ec23b0a543221a4ce77566b4d83416248b3f0db392c5ad7234b03538e2efc1e3f5e1906ff1e0907e6ff52a9db63ec1cec23e6a99490b06b9f49112cf376d934ad8c8a4d4e1894316a3f83ba766fb1cc1612ec7f0e9f83601458e732dc04cc8e1cbb5da09ef8a1376aaf5bfe4294369bbcf80be380cfcbcfe9034983e99b7714411b9bbabbd2b02e4789b6fadc87fdeb2fed24d6898c177d17f2a62c64e49ae497142f761ea674a1353c22bab76448034bf5be7fe2a6a7172d5547d4db6b9d82e6d2770b2657f3bfb1760782345f89cc3fcb5fcd39a7880e7376b214a39a139b35bd54d7bd65f0e96d913cb2c72b40e769f23ebfc517e2b4de277c403c1adc73d40ba4cd174eb463c2f30868f17e72f22012d8e51e7e035d8a4ca7c385a40c3500626d17dc9cb4d9bf442967 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0118Part00.lo_sum,
    Row0118Part01.lo_sum,
    Row0118Part02.lo_sum,
    Row0118Part03.lo_sum,
    Row0118Part04.lo_sum,
    Row0118Part05.lo_sum,
    Row0118Part06.lo_sum,
    Row0118Part07.lo_sum,
    Row0118Part08.lo_sum,
    Row0118Part09.lo_sum,
    Row0118Part10.lo_sum,
    Row0118Part11.lo_sum,
    Row0118Part12.lo_sum,
    Row0118Part13.lo_sum,
    Row0118Part14.lo_sum,
    Row0118Part15.lo_sum,
    Row0118Part16.lo_sum,
    Row0118Part17.lo_sum,
    Row0118Part18.lo_sum,
    Row0118Part19.lo_sum,
    Row0118Part20.lo_sum,
    Row0118Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0118Part00.hi⟩,
  ⟨highNodesPart01, Row0118Part01.hi⟩,
  ⟨highNodesPart02, Row0118Part02.hi⟩,
  ⟨highNodesPart03, Row0118Part03.hi⟩,
  ⟨highNodesPart04, Row0118Part04.hi⟩,
  ⟨highNodesPart05, Row0118Part05.hi⟩,
  ⟨highNodesPart06, Row0118Part06.hi⟩,
  ⟨highNodesPart07, Row0118Part07.hi⟩,
  ⟨highNodesPart08, Row0118Part08.hi⟩,
  ⟨highNodesPart09, Row0118Part09.hi⟩,
  ⟨highNodesPart10, Row0118Part10.hi⟩,
  ⟨highNodesPart11, Row0118Part11.hi⟩,
  ⟨highNodesPart12, Row0118Part12.hi⟩,
  ⟨highNodesPart13, Row0118Part13.hi⟩,
  ⟨highNodesPart14, Row0118Part14.hi⟩,
  ⟨highNodesPart15, Row0118Part15.hi⟩,
  ⟨highNodesPart16, Row0118Part16.hi⟩,
  ⟨highNodesPart17, Row0118Part17.hi⟩,
  ⟨highNodesPart18, Row0118Part18.hi⟩,
  ⟨highNodesPart19, Row0118Part19.hi⟩,
  ⟨highNodesPart20, Row0118Part20.hi⟩,
  ⟨highNodesPart21, Row0118Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xc1cc0cf8a653b7767bbc1085064b1c0e59890451d9ef17b39380b8b0302512ed82f6f63418188e7212e114138660d766555e28a44dbba431b514baff6eff636ddbcdfb2b5201f48b1a788047084859c5b8285436e8bc835e1a6fb842da3d7e69f6c9fc3f09e1b250e44348c1dd2bc2ce1f44a75625a08fc3c3c294d144ae68443f7bd0f1909ec23b0a543221a4ce77566b4d83416248b3f0db392c5ad7234b03538e2efc1e3f5e1906ff1e0907e6ff52a9db63ec1cec23e6a99490b06b9f49112cf376d934ad8c8a4d4e1894316a3f83ba766fb1cc1612ec7f0e9f83601458e732dc04cc8e1cbb5da09ef8a1376aaf5bfe4294369bbcf80be380cfcbcfe9034983e99b7714411b9bbabbd2b02e4789b6fadc87fdeb2fed24d6898c177d17f2a62c64e49ae497142f761ea674a1353c22bab76448034bf5be7fe2a6a7172d5547d4db6b9d82e6d2770b2657f3bfb1760782345f89cc3fcb5fcd39a7880e7376b214a39a139b35bd54d7bd65f0e96d913cb2c72b40e769f23ebfc517e2b4de277c403c1adc73d40ba4cd174eb463c2f30868f17e72f22012d8e51e7e035d8a4ca7c385a40c3500626d17dc9cb4d9bf44296c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0118Part00.hi_sum,
    Row0118Part01.hi_sum,
    Row0118Part02.hi_sum,
    Row0118Part03.hi_sum,
    Row0118Part04.hi_sum,
    Row0118Part05.hi_sum,
    Row0118Part06.hi_sum,
    Row0118Part07.hi_sum,
    Row0118Part08.hi_sum,
    Row0118Part09.hi_sum,
    Row0118Part10.hi_sum,
    Row0118Part11.hi_sum,
    Row0118Part12.hi_sum,
    Row0118Part13.hi_sum,
    Row0118Part14.hi_sum,
    Row0118Part15.hi_sum,
    Row0118Part16.hi_sum,
    Row0118Part17.hi_sum,
    Row0118Part18.hi_sum,
    Row0118Part19.hi_sum,
    Row0118Part20.hi_sum,
    Row0118Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (117 : Fin 1000) = true := by
  have hlo : (rowAt (117 : Fin 1000).val).lo = 0xc1cc0cf8a653b7767bbc1085064b1c0e59890451d9ef17b39380b8b0302512ed82f6f63418188e7212e114138660d766555e28a44dbba431b514baff6eff636ddbcdfb2b5201f48b1a788047084859c5b8285436e8bc835e1a6fb842da3d7e69f6c9fc3f09e1b250e44348c1dd2bc2ce1f44a75625a08fc3c3c294d144ae68443f7bd0f1909ec23b0a543221a4ce77566b4d83416248b3f0db392c5ad7234b03538e2efc1e3f5e1906ff1e0907e6ff52a9db63ec1cec23e6a99490b06b9f49112cf376d934ad8c8a4d4e1894316a3f83ba766fb1cc1612ec7f0e9f83601458e732dc04cc8e1cbb5da09ef8a1376aaf5bfe4294369bbcf80be380cfcbcfe9034983e99b7714411b9bbabbd2b02e4789b6fadc87fdeb2fed24d6898c177d17f2a62c64e49ae497142f761ea674a1353c22bab76448034bf5be7fe2a6a7172d5547d4db6b9d82e6d2770b2657f3bfb1760782345f89cc3fcb5fcd39a7880e7376b214a39a139b35bd54d7bd65f0e96d913cb2c72b40e769f23ebfc517e2b4de277c403c1adc73d40ba4cd174eb463c2f30868f17e72f22012d8e51e7e035d8a4ca7c385a40c3500626d17dc9cb4d9bf442967 := by decide +kernel
  have hden : bracketDen (focusAt (117 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xc1cc0cf8a653b7767bbc1085064b1c0e59890451d9ef17b39380b8b0302512ed82f6f63418188e7212e114138660d766555e28a44dbba431b514baff6eff636ddbcdfb2b5201f48b1a788047084859c5b8285436e8bc835e1a6fb842da3d7e69f6c9fc3f09e1b250e44348c1dd2bc2ce1f44a75625a08fc3c3c294d144ae68443f7bd0f1909ec23b0a543221a4ce77566b4d83416248b3f0db392c5ad7234b03538e2efc1e3f5e1906ff1e0907e6ff52a9db63ec1cec23e6a99490b06b9f49112cf376d934ad8c8a4d4e1894316a3f83ba766fb1cc1612ec7f0e9f83601458e732dc04cc8e1cbb5da09ef8a1376aaf5bfe4294369bbcf80be380cfcbcfe9034983e99b7714411b9bbabbd2b02e4789b6fadc87fdeb2fed24d6898c177d17f2a62c64e49ae497142f761ea674a1353c22bab76448034bf5be7fe2a6a7172d5547d4db6b9d82e6d2770b2657f3bfb1760782345f89cc3fcb5fcd39a7880e7376b214a39a139b35bd54d7bd65f0e96d913cb2c72b40e769f23ebfc517e2b4de277c403c1adc73d40ba4cd174eb463c2f30868f17e72f22012d8e51e7e035d8a4ca7c385a40c3500626d17dc9cb4d9bf442967 : ℤ) + 5 = 0xc1cc0cf8a653b7767bbc1085064b1c0e59890451d9ef17b39380b8b0302512ed82f6f63418188e7212e114138660d766555e28a44dbba431b514baff6eff636ddbcdfb2b5201f48b1a788047084859c5b8285436e8bc835e1a6fb842da3d7e69f6c9fc3f09e1b250e44348c1dd2bc2ce1f44a75625a08fc3c3c294d144ae68443f7bd0f1909ec23b0a543221a4ce77566b4d83416248b3f0db392c5ad7234b03538e2efc1e3f5e1906ff1e0907e6ff52a9db63ec1cec23e6a99490b06b9f49112cf376d934ad8c8a4d4e1894316a3f83ba766fb1cc1612ec7f0e9f83601458e732dc04cc8e1cbb5da09ef8a1376aaf5bfe4294369bbcf80be380cfcbcfe9034983e99b7714411b9bbabbd2b02e4789b6fadc87fdeb2fed24d6898c177d17f2a62c64e49ae497142f761ea674a1353c22bab76448034bf5be7fe2a6a7172d5547d4db6b9d82e6d2770b2657f3bfb1760782345f89cc3fcb5fcd39a7880e7376b214a39a139b35bd54d7bd65f0e96d913cb2c72b40e769f23ebfc517e2b4de277c403c1adc73d40ba4cd174eb463c2f30868f17e72f22012d8e51e7e035d8a4ca7c385a40c3500626d17dc9cb4d9bf44296c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0118 :
    betaHardy (catalogLo (117 : Fin 1000)) * betaHardy (catalogHi (117 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
