import Fujii.HardyHigh.Row0020Part00
import Fujii.HardyHigh.Row0020Part01
import Fujii.HardyHigh.Row0020Part02
import Fujii.HardyHigh.Row0020Part03
import Fujii.HardyHigh.Row0020Part04
import Fujii.HardyHigh.Row0020Part05
import Fujii.HardyHigh.Row0020Part06
import Fujii.HardyHigh.Row0020Part07
import Fujii.HardyHigh.Row0020Part08
import Fujii.HardyHigh.Row0020Part09
import Fujii.HardyHigh.Row0020Part10
import Fujii.HardyHigh.Row0020Part11
import Fujii.HardyHigh.Row0020Part12
import Fujii.HardyHigh.Row0020Part13
import Fujii.HardyHigh.Row0020Part14
import Fujii.HardyHigh.Row0020Part15
import Fujii.HardyHigh.Row0020Part16
import Fujii.HardyHigh.Row0020Part17
import Fujii.HardyHigh.Row0020Part18
import Fujii.HardyHigh.Row0020Part19
import Fujii.HardyHigh.Row0020Part20
import Fujii.HardyHigh.Row0020Part21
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
  ⟨highNodesPart00, Row0020Part00.lo⟩,
  ⟨highNodesPart01, Row0020Part01.lo⟩,
  ⟨highNodesPart02, Row0020Part02.lo⟩,
  ⟨highNodesPart03, Row0020Part03.lo⟩,
  ⟨highNodesPart04, Row0020Part04.lo⟩,
  ⟨highNodesPart05, Row0020Part05.lo⟩,
  ⟨highNodesPart06, Row0020Part06.lo⟩,
  ⟨highNodesPart07, Row0020Part07.lo⟩,
  ⟨highNodesPart08, Row0020Part08.lo⟩,
  ⟨highNodesPart09, Row0020Part09.lo⟩,
  ⟨highNodesPart10, Row0020Part10.lo⟩,
  ⟨highNodesPart11, Row0020Part11.lo⟩,
  ⟨highNodesPart12, Row0020Part12.lo⟩,
  ⟨highNodesPart13, Row0020Part13.lo⟩,
  ⟨highNodesPart14, Row0020Part14.lo⟩,
  ⟨highNodesPart15, Row0020Part15.lo⟩,
  ⟨highNodesPart16, Row0020Part16.lo⟩,
  ⟨highNodesPart17, Row0020Part17.lo⟩,
  ⟨highNodesPart18, Row0020Part18.lo⟩,
  ⟨highNodesPart19, Row0020Part19.lo⟩,
  ⟨highNodesPart20, Row0020Part20.lo⟩,
  ⟨highNodesPart21, Row0020Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x31b91f00dc6cbfd5c45f1d0033900835f8770989f0d53a04714ccf882a3d54933e09f3d2923c7c85a0dd25bda7914706145813362be8fb39b241c7261dda51469ad57cc74c7c44cbd98993175abfd1d3680a9e2cfc2d76159db1522d8ef6da98823aab3abc742164e313ee7567e14b00d7d1b4427cda1c26ea68f45ab803e20dbba38dfd1d3494ff4e5c87a7a5259485a5f56e9d99867bdfe657f23705d10effb1b66177a7f4d1818d7632b139f9f2940c7b815ccc1494b67f902aa6e54d802044100e3e2526e2c0a33924e52783a48a33ad132d2fd083edbb68a06cd996c213813e701a5e8bdcf93866b19cf78f60ee2e97492315dd119fe9af991d38ba98cb6b53424043e3b9b1586bbab8c6dc9eab8ce3c31ec3f83c5346fd440230dec89d4a327dbf660558bd07d1b9d332083d917fe7a2c836f7afd3ab71590cd46c54ab8399f543569ad532e95b8f8781f1c1c8a0b8a1617a68568ca30c7896538f78e95963f992b785e49d57bdce88dae3a7d6e16fb430ad9eeefed438c175f6cc66a1833de8de07fb920a7daee23eb8bcfb56af5bc215f7be254b4ebecc5695564d00332431fd4267e8cf639e5686c37e331a8c (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0020Part00.lo_sum,
    Row0020Part01.lo_sum,
    Row0020Part02.lo_sum,
    Row0020Part03.lo_sum,
    Row0020Part04.lo_sum,
    Row0020Part05.lo_sum,
    Row0020Part06.lo_sum,
    Row0020Part07.lo_sum,
    Row0020Part08.lo_sum,
    Row0020Part09.lo_sum,
    Row0020Part10.lo_sum,
    Row0020Part11.lo_sum,
    Row0020Part12.lo_sum,
    Row0020Part13.lo_sum,
    Row0020Part14.lo_sum,
    Row0020Part15.lo_sum,
    Row0020Part16.lo_sum,
    Row0020Part17.lo_sum,
    Row0020Part18.lo_sum,
    Row0020Part19.lo_sum,
    Row0020Part20.lo_sum,
    Row0020Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0020Part00.hi⟩,
  ⟨highNodesPart01, Row0020Part01.hi⟩,
  ⟨highNodesPart02, Row0020Part02.hi⟩,
  ⟨highNodesPart03, Row0020Part03.hi⟩,
  ⟨highNodesPart04, Row0020Part04.hi⟩,
  ⟨highNodesPart05, Row0020Part05.hi⟩,
  ⟨highNodesPart06, Row0020Part06.hi⟩,
  ⟨highNodesPart07, Row0020Part07.hi⟩,
  ⟨highNodesPart08, Row0020Part08.hi⟩,
  ⟨highNodesPart09, Row0020Part09.hi⟩,
  ⟨highNodesPart10, Row0020Part10.hi⟩,
  ⟨highNodesPart11, Row0020Part11.hi⟩,
  ⟨highNodesPart12, Row0020Part12.hi⟩,
  ⟨highNodesPart13, Row0020Part13.hi⟩,
  ⟨highNodesPart14, Row0020Part14.hi⟩,
  ⟨highNodesPart15, Row0020Part15.hi⟩,
  ⟨highNodesPart16, Row0020Part16.hi⟩,
  ⟨highNodesPart17, Row0020Part17.hi⟩,
  ⟨highNodesPart18, Row0020Part18.hi⟩,
  ⟨highNodesPart19, Row0020Part19.hi⟩,
  ⟨highNodesPart20, Row0020Part20.hi⟩,
  ⟨highNodesPart21, Row0020Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x31b91f00dc6cbfd5c45f1d0033900835f8770989f0d53a04714ccf882a3d54933e09f3d2923c7c85a0dd25bda7914706145813362be8fb39b241c7261dda51469ad57cc74c7c44cbd98993175abfd1d3680a9e2cfc2d76159db1522d8ef6da98823aab3abc742164e313ee7567e14b00d7d1b4427cda1c26ea68f45ab803e20dbba38dfd1d3494ff4e5c87a7a5259485a5f56e9d99867bdfe657f23705d10effb1b66177a7f4d1818d7632b139f9f2940c7b815ccc1494b67f902aa6e54d802044100e3e2526e2c0a33924e52783a48a33ad132d2fd083edbb68a06cd996c213813e701a5e8bdcf93866b19cf78f60ee2e97492315dd119fe9af991d38ba98cb6b53424043e3b9b1586bbab8c6dc9eab8ce3c31ec3f83c5346fd440230dec89d4a327dbf660558bd07d1b9d332083d917fe7a2c836f7afd3ab71590cd46c54ab8399f543569ad532e95b8f8781f1c1c8a0b8a1617a68568ca30c7896538f78e95963f992b785e49d57bdce88dae3a7d6e16fb430ad9eeefed438c175f6cc66a1833de8de07fb920a7daee23eb8bcfb56af5bc215f7be254b4ebecc5695564d00332431fd4267e8cf639e5686c37e331a91 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0020Part00.hi_sum,
    Row0020Part01.hi_sum,
    Row0020Part02.hi_sum,
    Row0020Part03.hi_sum,
    Row0020Part04.hi_sum,
    Row0020Part05.hi_sum,
    Row0020Part06.hi_sum,
    Row0020Part07.hi_sum,
    Row0020Part08.hi_sum,
    Row0020Part09.hi_sum,
    Row0020Part10.hi_sum,
    Row0020Part11.hi_sum,
    Row0020Part12.hi_sum,
    Row0020Part13.hi_sum,
    Row0020Part14.hi_sum,
    Row0020Part15.hi_sum,
    Row0020Part16.hi_sum,
    Row0020Part17.hi_sum,
    Row0020Part18.hi_sum,
    Row0020Part19.hi_sum,
    Row0020Part20.hi_sum,
    Row0020Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (19 : Fin 1000) = true := by
  have hlo : (rowAt (19 : Fin 1000).val).lo = 0x31b91f00dc6cbfd5c45f1d0033900835f8770989f0d53a04714ccf882a3d54933e09f3d2923c7c85a0dd25bda7914706145813362be8fb39b241c7261dda51469ad57cc74c7c44cbd98993175abfd1d3680a9e2cfc2d76159db1522d8ef6da98823aab3abc742164e313ee7567e14b00d7d1b4427cda1c26ea68f45ab803e20dbba38dfd1d3494ff4e5c87a7a5259485a5f56e9d99867bdfe657f23705d10effb1b66177a7f4d1818d7632b139f9f2940c7b815ccc1494b67f902aa6e54d802044100e3e2526e2c0a33924e52783a48a33ad132d2fd083edbb68a06cd996c213813e701a5e8bdcf93866b19cf78f60ee2e97492315dd119fe9af991d38ba98cb6b53424043e3b9b1586bbab8c6dc9eab8ce3c31ec3f83c5346fd440230dec89d4a327dbf660558bd07d1b9d332083d917fe7a2c836f7afd3ab71590cd46c54ab8399f543569ad532e95b8f8781f1c1c8a0b8a1617a68568ca30c7896538f78e95963f992b785e49d57bdce88dae3a7d6e16fb430ad9eeefed438c175f6cc66a1833de8de07fb920a7daee23eb8bcfb56af5bc215f7be254b4ebecc5695564d00332431fd4267e8cf639e5686c37e331a8c := by decide +kernel
  have hden : bracketDen (focusAt (19 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x31b91f00dc6cbfd5c45f1d0033900835f8770989f0d53a04714ccf882a3d54933e09f3d2923c7c85a0dd25bda7914706145813362be8fb39b241c7261dda51469ad57cc74c7c44cbd98993175abfd1d3680a9e2cfc2d76159db1522d8ef6da98823aab3abc742164e313ee7567e14b00d7d1b4427cda1c26ea68f45ab803e20dbba38dfd1d3494ff4e5c87a7a5259485a5f56e9d99867bdfe657f23705d10effb1b66177a7f4d1818d7632b139f9f2940c7b815ccc1494b67f902aa6e54d802044100e3e2526e2c0a33924e52783a48a33ad132d2fd083edbb68a06cd996c213813e701a5e8bdcf93866b19cf78f60ee2e97492315dd119fe9af991d38ba98cb6b53424043e3b9b1586bbab8c6dc9eab8ce3c31ec3f83c5346fd440230dec89d4a327dbf660558bd07d1b9d332083d917fe7a2c836f7afd3ab71590cd46c54ab8399f543569ad532e95b8f8781f1c1c8a0b8a1617a68568ca30c7896538f78e95963f992b785e49d57bdce88dae3a7d6e16fb430ad9eeefed438c175f6cc66a1833de8de07fb920a7daee23eb8bcfb56af5bc215f7be254b4ebecc5695564d00332431fd4267e8cf639e5686c37e331a8c : ℤ) + 5 = 0x31b91f00dc6cbfd5c45f1d0033900835f8770989f0d53a04714ccf882a3d54933e09f3d2923c7c85a0dd25bda7914706145813362be8fb39b241c7261dda51469ad57cc74c7c44cbd98993175abfd1d3680a9e2cfc2d76159db1522d8ef6da98823aab3abc742164e313ee7567e14b00d7d1b4427cda1c26ea68f45ab803e20dbba38dfd1d3494ff4e5c87a7a5259485a5f56e9d99867bdfe657f23705d10effb1b66177a7f4d1818d7632b139f9f2940c7b815ccc1494b67f902aa6e54d802044100e3e2526e2c0a33924e52783a48a33ad132d2fd083edbb68a06cd996c213813e701a5e8bdcf93866b19cf78f60ee2e97492315dd119fe9af991d38ba98cb6b53424043e3b9b1586bbab8c6dc9eab8ce3c31ec3f83c5346fd440230dec89d4a327dbf660558bd07d1b9d332083d917fe7a2c836f7afd3ab71590cd46c54ab8399f543569ad532e95b8f8781f1c1c8a0b8a1617a68568ca30c7896538f78e95963f992b785e49d57bdce88dae3a7d6e16fb430ad9eeefed438c175f6cc66a1833de8de07fb920a7daee23eb8bcfb56af5bc215f7be254b4ebecc5695564d00332431fd4267e8cf639e5686c37e331a91 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0020 :
    betaHardy (catalogLo (19 : Fin 1000)) * betaHardy (catalogHi (19 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
