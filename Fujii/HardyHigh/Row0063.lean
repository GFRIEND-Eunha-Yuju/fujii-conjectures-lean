import Fujii.HardyHigh.Row0063Part00
import Fujii.HardyHigh.Row0063Part01
import Fujii.HardyHigh.Row0063Part02
import Fujii.HardyHigh.Row0063Part03
import Fujii.HardyHigh.Row0063Part04
import Fujii.HardyHigh.Row0063Part05
import Fujii.HardyHigh.Row0063Part06
import Fujii.HardyHigh.Row0063Part07
import Fujii.HardyHigh.Row0063Part08
import Fujii.HardyHigh.Row0063Part09
import Fujii.HardyHigh.Row0063Part10
import Fujii.HardyHigh.Row0063Part11
import Fujii.HardyHigh.Row0063Part12
import Fujii.HardyHigh.Row0063Part13
import Fujii.HardyHigh.Row0063Part14
import Fujii.HardyHigh.Row0063Part15
import Fujii.HardyHigh.Row0063Part16
import Fujii.HardyHigh.Row0063Part17
import Fujii.HardyHigh.Row0063Part18
import Fujii.HardyHigh.Row0063Part19
import Fujii.HardyHigh.Row0063Part20
import Fujii.HardyHigh.Row0063Part21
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
  ⟨highNodesPart00, Row0063Part00.lo⟩,
  ⟨highNodesPart01, Row0063Part01.lo⟩,
  ⟨highNodesPart02, Row0063Part02.lo⟩,
  ⟨highNodesPart03, Row0063Part03.lo⟩,
  ⟨highNodesPart04, Row0063Part04.lo⟩,
  ⟨highNodesPart05, Row0063Part05.lo⟩,
  ⟨highNodesPart06, Row0063Part06.lo⟩,
  ⟨highNodesPart07, Row0063Part07.lo⟩,
  ⟨highNodesPart08, Row0063Part08.lo⟩,
  ⟨highNodesPart09, Row0063Part09.lo⟩,
  ⟨highNodesPart10, Row0063Part10.lo⟩,
  ⟨highNodesPart11, Row0063Part11.lo⟩,
  ⟨highNodesPart12, Row0063Part12.lo⟩,
  ⟨highNodesPart13, Row0063Part13.lo⟩,
  ⟨highNodesPart14, Row0063Part14.lo⟩,
  ⟨highNodesPart15, Row0063Part15.lo⟩,
  ⟨highNodesPart16, Row0063Part16.lo⟩,
  ⟨highNodesPart17, Row0063Part17.lo⟩,
  ⟨highNodesPart18, Row0063Part18.lo⟩,
  ⟨highNodesPart19, Row0063Part19.lo⟩,
  ⟨highNodesPart20, Row0063Part20.lo⟩,
  ⟨highNodesPart21, Row0063Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x76899d29ecf8078996dfb582719bdeb3cbcd05806b1801cd11c8a434dd25a04cc2655ed4ce35cacc53d8288f54a2f728bc19804484121761451a45069dcc5af4859d1693f0ba0f16141a38a73747594cae20dfbe18562e6f37c0f97279ddcdda773f0ef5d1a1af4bb492fc654e568507c459318cbc5191ac2d418385f757a77b75ea4819e9dc54621c4b17a184ea161c2c53281a73b410fd21fbeb8235c418a19da30043ab2577fc1a7abee11bdc53be3541e05b3bd03636aedb358c8f9f168e2658085551730f78911a6f0723539789325bdba35ad57f9d05a18d09bc59267f6a231e1657c632b40e0e8978483107aa31519b95c5c84493a4137295f433d3660d995e133a91b25e71a796afcfad3e67e61c496e30c71c79da4fcc5a13434f54ff66ec0a967ec311bc96c43835bed297c1e2845d5ade9d96866d1bb418fcdfdf15b64d4534d991384b130230b4c8053237d77330bd1e2f5394b6e3f675b242c77d07b56adc75e060101855dbe5477edd1fb3729a106d4c6d63872f1d195b79b6098de81c1cf667fe69d65fa68746d5c628dd7ac2aff544b87c9d802b6d0b5b96e3a86fa169016ff9f7a16a1ff6ac859bf5 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0063Part00.lo_sum,
    Row0063Part01.lo_sum,
    Row0063Part02.lo_sum,
    Row0063Part03.lo_sum,
    Row0063Part04.lo_sum,
    Row0063Part05.lo_sum,
    Row0063Part06.lo_sum,
    Row0063Part07.lo_sum,
    Row0063Part08.lo_sum,
    Row0063Part09.lo_sum,
    Row0063Part10.lo_sum,
    Row0063Part11.lo_sum,
    Row0063Part12.lo_sum,
    Row0063Part13.lo_sum,
    Row0063Part14.lo_sum,
    Row0063Part15.lo_sum,
    Row0063Part16.lo_sum,
    Row0063Part17.lo_sum,
    Row0063Part18.lo_sum,
    Row0063Part19.lo_sum,
    Row0063Part20.lo_sum,
    Row0063Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0063Part00.hi⟩,
  ⟨highNodesPart01, Row0063Part01.hi⟩,
  ⟨highNodesPart02, Row0063Part02.hi⟩,
  ⟨highNodesPart03, Row0063Part03.hi⟩,
  ⟨highNodesPart04, Row0063Part04.hi⟩,
  ⟨highNodesPart05, Row0063Part05.hi⟩,
  ⟨highNodesPart06, Row0063Part06.hi⟩,
  ⟨highNodesPart07, Row0063Part07.hi⟩,
  ⟨highNodesPart08, Row0063Part08.hi⟩,
  ⟨highNodesPart09, Row0063Part09.hi⟩,
  ⟨highNodesPart10, Row0063Part10.hi⟩,
  ⟨highNodesPart11, Row0063Part11.hi⟩,
  ⟨highNodesPart12, Row0063Part12.hi⟩,
  ⟨highNodesPart13, Row0063Part13.hi⟩,
  ⟨highNodesPart14, Row0063Part14.hi⟩,
  ⟨highNodesPart15, Row0063Part15.hi⟩,
  ⟨highNodesPart16, Row0063Part16.hi⟩,
  ⟨highNodesPart17, Row0063Part17.hi⟩,
  ⟨highNodesPart18, Row0063Part18.hi⟩,
  ⟨highNodesPart19, Row0063Part19.hi⟩,
  ⟨highNodesPart20, Row0063Part20.hi⟩,
  ⟨highNodesPart21, Row0063Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x76899d29ecf8078996dfb582719bdeb3cbcd05806b1801cd11c8a434dd25a04cc2655ed4ce35cacc53d8288f54a2f728bc19804484121761451a45069dcc5af4859d1693f0ba0f16141a38a73747594cae20dfbe18562e6f37c0f97279ddcdda773f0ef5d1a1af4bb492fc654e568507c459318cbc5191ac2d418385f757a77b75ea4819e9dc54621c4b17a184ea161c2c53281a73b410fd21fbeb8235c418a19da30043ab2577fc1a7abee11bdc53be3541e05b3bd03636aedb358c8f9f168e2658085551730f78911a6f0723539789325bdba35ad57f9d05a18d09bc59267f6a231e1657c632b40e0e8978483107aa31519b95c5c84493a4137295f433d3660d995e133a91b25e71a796afcfad3e67e61c496e30c71c79da4fcc5a13434f54ff66ec0a967ec311bc96c43835bed297c1e2845d5ade9d96866d1bb418fcdfdf15b64d4534d991384b130230b4c8053237d77330bd1e2f5394b6e3f675b242c77d07b56adc75e060101855dbe5477edd1fb3729a106d4c6d63872f1d195b79b6098de81c1cf667fe69d65fa68746d5c628dd7ac2aff544b87c9d802b6d0b5b96e3a86fa169016ff9f7a16a1ff6ac859bfa (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0063Part00.hi_sum,
    Row0063Part01.hi_sum,
    Row0063Part02.hi_sum,
    Row0063Part03.hi_sum,
    Row0063Part04.hi_sum,
    Row0063Part05.hi_sum,
    Row0063Part06.hi_sum,
    Row0063Part07.hi_sum,
    Row0063Part08.hi_sum,
    Row0063Part09.hi_sum,
    Row0063Part10.hi_sum,
    Row0063Part11.hi_sum,
    Row0063Part12.hi_sum,
    Row0063Part13.hi_sum,
    Row0063Part14.hi_sum,
    Row0063Part15.hi_sum,
    Row0063Part16.hi_sum,
    Row0063Part17.hi_sum,
    Row0063Part18.hi_sum,
    Row0063Part19.hi_sum,
    Row0063Part20.hi_sum,
    Row0063Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (62 : Fin 1000) = true := by
  have hlo : (rowAt (62 : Fin 1000).val).lo = 0x76899d29ecf8078996dfb582719bdeb3cbcd05806b1801cd11c8a434dd25a04cc2655ed4ce35cacc53d8288f54a2f728bc19804484121761451a45069dcc5af4859d1693f0ba0f16141a38a73747594cae20dfbe18562e6f37c0f97279ddcdda773f0ef5d1a1af4bb492fc654e568507c459318cbc5191ac2d418385f757a77b75ea4819e9dc54621c4b17a184ea161c2c53281a73b410fd21fbeb8235c418a19da30043ab2577fc1a7abee11bdc53be3541e05b3bd03636aedb358c8f9f168e2658085551730f78911a6f0723539789325bdba35ad57f9d05a18d09bc59267f6a231e1657c632b40e0e8978483107aa31519b95c5c84493a4137295f433d3660d995e133a91b25e71a796afcfad3e67e61c496e30c71c79da4fcc5a13434f54ff66ec0a967ec311bc96c43835bed297c1e2845d5ade9d96866d1bb418fcdfdf15b64d4534d991384b130230b4c8053237d77330bd1e2f5394b6e3f675b242c77d07b56adc75e060101855dbe5477edd1fb3729a106d4c6d63872f1d195b79b6098de81c1cf667fe69d65fa68746d5c628dd7ac2aff544b87c9d802b6d0b5b96e3a86fa169016ff9f7a16a1ff6ac859bf5 := by decide +kernel
  have hden : bracketDen (focusAt (62 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x76899d29ecf8078996dfb582719bdeb3cbcd05806b1801cd11c8a434dd25a04cc2655ed4ce35cacc53d8288f54a2f728bc19804484121761451a45069dcc5af4859d1693f0ba0f16141a38a73747594cae20dfbe18562e6f37c0f97279ddcdda773f0ef5d1a1af4bb492fc654e568507c459318cbc5191ac2d418385f757a77b75ea4819e9dc54621c4b17a184ea161c2c53281a73b410fd21fbeb8235c418a19da30043ab2577fc1a7abee11bdc53be3541e05b3bd03636aedb358c8f9f168e2658085551730f78911a6f0723539789325bdba35ad57f9d05a18d09bc59267f6a231e1657c632b40e0e8978483107aa31519b95c5c84493a4137295f433d3660d995e133a91b25e71a796afcfad3e67e61c496e30c71c79da4fcc5a13434f54ff66ec0a967ec311bc96c43835bed297c1e2845d5ade9d96866d1bb418fcdfdf15b64d4534d991384b130230b4c8053237d77330bd1e2f5394b6e3f675b242c77d07b56adc75e060101855dbe5477edd1fb3729a106d4c6d63872f1d195b79b6098de81c1cf667fe69d65fa68746d5c628dd7ac2aff544b87c9d802b6d0b5b96e3a86fa169016ff9f7a16a1ff6ac859bf5 : ℤ) + 5 = 0x76899d29ecf8078996dfb582719bdeb3cbcd05806b1801cd11c8a434dd25a04cc2655ed4ce35cacc53d8288f54a2f728bc19804484121761451a45069dcc5af4859d1693f0ba0f16141a38a73747594cae20dfbe18562e6f37c0f97279ddcdda773f0ef5d1a1af4bb492fc654e568507c459318cbc5191ac2d418385f757a77b75ea4819e9dc54621c4b17a184ea161c2c53281a73b410fd21fbeb8235c418a19da30043ab2577fc1a7abee11bdc53be3541e05b3bd03636aedb358c8f9f168e2658085551730f78911a6f0723539789325bdba35ad57f9d05a18d09bc59267f6a231e1657c632b40e0e8978483107aa31519b95c5c84493a4137295f433d3660d995e133a91b25e71a796afcfad3e67e61c496e30c71c79da4fcc5a13434f54ff66ec0a967ec311bc96c43835bed297c1e2845d5ade9d96866d1bb418fcdfdf15b64d4534d991384b130230b4c8053237d77330bd1e2f5394b6e3f675b242c77d07b56adc75e060101855dbe5477edd1fb3729a106d4c6d63872f1d195b79b6098de81c1cf667fe69d65fa68746d5c628dd7ac2aff544b87c9d802b6d0b5b96e3a86fa169016ff9f7a16a1ff6ac859bfa by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0063 :
    betaHardy (catalogLo (62 : Fin 1000)) * betaHardy (catalogHi (62 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
