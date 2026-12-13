import Fujii.HardyHigh.Row0060Part00
import Fujii.HardyHigh.Row0060Part01
import Fujii.HardyHigh.Row0060Part02
import Fujii.HardyHigh.Row0060Part03
import Fujii.HardyHigh.Row0060Part04
import Fujii.HardyHigh.Row0060Part05
import Fujii.HardyHigh.Row0060Part06
import Fujii.HardyHigh.Row0060Part07
import Fujii.HardyHigh.Row0060Part08
import Fujii.HardyHigh.Row0060Part09
import Fujii.HardyHigh.Row0060Part10
import Fujii.HardyHigh.Row0060Part11
import Fujii.HardyHigh.Row0060Part12
import Fujii.HardyHigh.Row0060Part13
import Fujii.HardyHigh.Row0060Part14
import Fujii.HardyHigh.Row0060Part15
import Fujii.HardyHigh.Row0060Part16
import Fujii.HardyHigh.Row0060Part17
import Fujii.HardyHigh.Row0060Part18
import Fujii.HardyHigh.Row0060Part19
import Fujii.HardyHigh.Row0060Part20
import Fujii.HardyHigh.Row0060Part21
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
  ⟨highNodesPart00, Row0060Part00.lo⟩,
  ⟨highNodesPart01, Row0060Part01.lo⟩,
  ⟨highNodesPart02, Row0060Part02.lo⟩,
  ⟨highNodesPart03, Row0060Part03.lo⟩,
  ⟨highNodesPart04, Row0060Part04.lo⟩,
  ⟨highNodesPart05, Row0060Part05.lo⟩,
  ⟨highNodesPart06, Row0060Part06.lo⟩,
  ⟨highNodesPart07, Row0060Part07.lo⟩,
  ⟨highNodesPart08, Row0060Part08.lo⟩,
  ⟨highNodesPart09, Row0060Part09.lo⟩,
  ⟨highNodesPart10, Row0060Part10.lo⟩,
  ⟨highNodesPart11, Row0060Part11.lo⟩,
  ⟨highNodesPart12, Row0060Part12.lo⟩,
  ⟨highNodesPart13, Row0060Part13.lo⟩,
  ⟨highNodesPart14, Row0060Part14.lo⟩,
  ⟨highNodesPart15, Row0060Part15.lo⟩,
  ⟨highNodesPart16, Row0060Part16.lo⟩,
  ⟨highNodesPart17, Row0060Part17.lo⟩,
  ⟨highNodesPart18, Row0060Part18.lo⟩,
  ⟨highNodesPart19, Row0060Part19.lo⟩,
  ⟨highNodesPart20, Row0060Part20.lo⟩,
  ⟨highNodesPart21, Row0060Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x71d09670ebd992f452db54a22250ed63fb553e7422d5c71a9d5ea509277a4bf990f738e0f1e926f9e758ccd061280a1f25d8f8d549089c43483c07211746d55f851a6045b77d947ccfc460fda5d73c207a3ea64e5fff6f321a0bb0cccded9982eb2e3eb5ec2c5165f0282d6157a971d3b2e1246c2c4af84f25dc169865c9adfc5790f566e94c97695111d4d8e880cea1a46b8c48afa9da3b0af62a669ff183655d6649942eea4b65fcb67420e90a16e8867b78b69988415772d0746e01ce1dc9d3343201818415cc04a40342346e8e7fe5a790d2bc1ae9b0a543f753286100c1a59adc595ab5439d66fc190db90cf53f50d7138a1f468e80b878e07e54613192459476863b6d49c3a8565f038f677349a94da83b3d12eeccd61d648453689c5d3a80785a6b560ecc3efdeadbe8157d40819a973569c1d419f94ebf82eac6b8c5bafd64d4aafa886d944a8831afd0dc82ecda38c7ab7f66c269d85735abe801b6c05200ec99406cf770ae0ad753b4ccf525c0c23ff638db4ec61bc0b93afb6da53b4a9aa8553cf3d7e36f23a04c71b6b0738c3b036ab1b8da0bedc7f08561aeb4eb562e4cf87307e7f88f6e6a3fbd2f0407 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0060Part00.lo_sum,
    Row0060Part01.lo_sum,
    Row0060Part02.lo_sum,
    Row0060Part03.lo_sum,
    Row0060Part04.lo_sum,
    Row0060Part05.lo_sum,
    Row0060Part06.lo_sum,
    Row0060Part07.lo_sum,
    Row0060Part08.lo_sum,
    Row0060Part09.lo_sum,
    Row0060Part10.lo_sum,
    Row0060Part11.lo_sum,
    Row0060Part12.lo_sum,
    Row0060Part13.lo_sum,
    Row0060Part14.lo_sum,
    Row0060Part15.lo_sum,
    Row0060Part16.lo_sum,
    Row0060Part17.lo_sum,
    Row0060Part18.lo_sum,
    Row0060Part19.lo_sum,
    Row0060Part20.lo_sum,
    Row0060Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0060Part00.hi⟩,
  ⟨highNodesPart01, Row0060Part01.hi⟩,
  ⟨highNodesPart02, Row0060Part02.hi⟩,
  ⟨highNodesPart03, Row0060Part03.hi⟩,
  ⟨highNodesPart04, Row0060Part04.hi⟩,
  ⟨highNodesPart05, Row0060Part05.hi⟩,
  ⟨highNodesPart06, Row0060Part06.hi⟩,
  ⟨highNodesPart07, Row0060Part07.hi⟩,
  ⟨highNodesPart08, Row0060Part08.hi⟩,
  ⟨highNodesPart09, Row0060Part09.hi⟩,
  ⟨highNodesPart10, Row0060Part10.hi⟩,
  ⟨highNodesPart11, Row0060Part11.hi⟩,
  ⟨highNodesPart12, Row0060Part12.hi⟩,
  ⟨highNodesPart13, Row0060Part13.hi⟩,
  ⟨highNodesPart14, Row0060Part14.hi⟩,
  ⟨highNodesPart15, Row0060Part15.hi⟩,
  ⟨highNodesPart16, Row0060Part16.hi⟩,
  ⟨highNodesPart17, Row0060Part17.hi⟩,
  ⟨highNodesPart18, Row0060Part18.hi⟩,
  ⟨highNodesPart19, Row0060Part19.hi⟩,
  ⟨highNodesPart20, Row0060Part20.hi⟩,
  ⟨highNodesPart21, Row0060Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x71d09670ebd992f452db54a22250ed63fb553e7422d5c71a9d5ea509277a4bf990f738e0f1e926f9e758ccd061280a1f25d8f8d549089c43483c07211746d55f851a6045b77d947ccfc460fda5d73c207a3ea64e5fff6f321a0bb0cccded9982eb2e3eb5ec2c5165f0282d6157a971d3b2e1246c2c4af84f25dc169865c9adfc5790f566e94c97695111d4d8e880cea1a46b8c48afa9da3b0af62a669ff183655d6649942eea4b65fcb67420e90a16e8867b78b69988415772d0746e01ce1dc9d3343201818415cc04a40342346e8e7fe5a790d2bc1ae9b0a543f753286100c1a59adc595ab5439d66fc190db90cf53f50d7138a1f468e80b878e07e54613192459476863b6d49c3a8565f038f677349a94da83b3d12eeccd61d648453689c5d3a80785a6b560ecc3efdeadbe8157d40819a973569c1d419f94ebf82eac6b8c5bafd64d4aafa886d944a8831afd0dc82ecda38c7ab7f66c269d85735abe801b6c05200ec99406cf770ae0ad753b4ccf525c0c23ff638db4ec61bc0b93afb6da53b4a9aa8553cf3d7e36f23a04c71b6b0738c3b036ab1b8da0bedc7f08561aeb4eb562e4cf87307e7f88f6e6a3fbd2f040c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0060Part00.hi_sum,
    Row0060Part01.hi_sum,
    Row0060Part02.hi_sum,
    Row0060Part03.hi_sum,
    Row0060Part04.hi_sum,
    Row0060Part05.hi_sum,
    Row0060Part06.hi_sum,
    Row0060Part07.hi_sum,
    Row0060Part08.hi_sum,
    Row0060Part09.hi_sum,
    Row0060Part10.hi_sum,
    Row0060Part11.hi_sum,
    Row0060Part12.hi_sum,
    Row0060Part13.hi_sum,
    Row0060Part14.hi_sum,
    Row0060Part15.hi_sum,
    Row0060Part16.hi_sum,
    Row0060Part17.hi_sum,
    Row0060Part18.hi_sum,
    Row0060Part19.hi_sum,
    Row0060Part20.hi_sum,
    Row0060Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (59 : Fin 1000) = true := by
  have hlo : (rowAt (59 : Fin 1000).val).lo = 0x71d09670ebd992f452db54a22250ed63fb553e7422d5c71a9d5ea509277a4bf990f738e0f1e926f9e758ccd061280a1f25d8f8d549089c43483c07211746d55f851a6045b77d947ccfc460fda5d73c207a3ea64e5fff6f321a0bb0cccded9982eb2e3eb5ec2c5165f0282d6157a971d3b2e1246c2c4af84f25dc169865c9adfc5790f566e94c97695111d4d8e880cea1a46b8c48afa9da3b0af62a669ff183655d6649942eea4b65fcb67420e90a16e8867b78b69988415772d0746e01ce1dc9d3343201818415cc04a40342346e8e7fe5a790d2bc1ae9b0a543f753286100c1a59adc595ab5439d66fc190db90cf53f50d7138a1f468e80b878e07e54613192459476863b6d49c3a8565f038f677349a94da83b3d12eeccd61d648453689c5d3a80785a6b560ecc3efdeadbe8157d40819a973569c1d419f94ebf82eac6b8c5bafd64d4aafa886d944a8831afd0dc82ecda38c7ab7f66c269d85735abe801b6c05200ec99406cf770ae0ad753b4ccf525c0c23ff638db4ec61bc0b93afb6da53b4a9aa8553cf3d7e36f23a04c71b6b0738c3b036ab1b8da0bedc7f08561aeb4eb562e4cf87307e7f88f6e6a3fbd2f0407 := by decide +kernel
  have hden : bracketDen (focusAt (59 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x71d09670ebd992f452db54a22250ed63fb553e7422d5c71a9d5ea509277a4bf990f738e0f1e926f9e758ccd061280a1f25d8f8d549089c43483c07211746d55f851a6045b77d947ccfc460fda5d73c207a3ea64e5fff6f321a0bb0cccded9982eb2e3eb5ec2c5165f0282d6157a971d3b2e1246c2c4af84f25dc169865c9adfc5790f566e94c97695111d4d8e880cea1a46b8c48afa9da3b0af62a669ff183655d6649942eea4b65fcb67420e90a16e8867b78b69988415772d0746e01ce1dc9d3343201818415cc04a40342346e8e7fe5a790d2bc1ae9b0a543f753286100c1a59adc595ab5439d66fc190db90cf53f50d7138a1f468e80b878e07e54613192459476863b6d49c3a8565f038f677349a94da83b3d12eeccd61d648453689c5d3a80785a6b560ecc3efdeadbe8157d40819a973569c1d419f94ebf82eac6b8c5bafd64d4aafa886d944a8831afd0dc82ecda38c7ab7f66c269d85735abe801b6c05200ec99406cf770ae0ad753b4ccf525c0c23ff638db4ec61bc0b93afb6da53b4a9aa8553cf3d7e36f23a04c71b6b0738c3b036ab1b8da0bedc7f08561aeb4eb562e4cf87307e7f88f6e6a3fbd2f0407 : ℤ) + 5 = 0x71d09670ebd992f452db54a22250ed63fb553e7422d5c71a9d5ea509277a4bf990f738e0f1e926f9e758ccd061280a1f25d8f8d549089c43483c07211746d55f851a6045b77d947ccfc460fda5d73c207a3ea64e5fff6f321a0bb0cccded9982eb2e3eb5ec2c5165f0282d6157a971d3b2e1246c2c4af84f25dc169865c9adfc5790f566e94c97695111d4d8e880cea1a46b8c48afa9da3b0af62a669ff183655d6649942eea4b65fcb67420e90a16e8867b78b69988415772d0746e01ce1dc9d3343201818415cc04a40342346e8e7fe5a790d2bc1ae9b0a543f753286100c1a59adc595ab5439d66fc190db90cf53f50d7138a1f468e80b878e07e54613192459476863b6d49c3a8565f038f677349a94da83b3d12eeccd61d648453689c5d3a80785a6b560ecc3efdeadbe8157d40819a973569c1d419f94ebf82eac6b8c5bafd64d4aafa886d944a8831afd0dc82ecda38c7ab7f66c269d85735abe801b6c05200ec99406cf770ae0ad753b4ccf525c0c23ff638db4ec61bc0b93afb6da53b4a9aa8553cf3d7e36f23a04c71b6b0738c3b036ab1b8da0bedc7f08561aeb4eb562e4cf87307e7f88f6e6a3fbd2f040c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0060 :
    betaHardy (catalogLo (59 : Fin 1000)) * betaHardy (catalogHi (59 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
