import Fujii.HardyHigh.Row0131Part00
import Fujii.HardyHigh.Row0131Part01
import Fujii.HardyHigh.Row0131Part02
import Fujii.HardyHigh.Row0131Part03
import Fujii.HardyHigh.Row0131Part04
import Fujii.HardyHigh.Row0131Part05
import Fujii.HardyHigh.Row0131Part06
import Fujii.HardyHigh.Row0131Part07
import Fujii.HardyHigh.Row0131Part08
import Fujii.HardyHigh.Row0131Part09
import Fujii.HardyHigh.Row0131Part10
import Fujii.HardyHigh.Row0131Part11
import Fujii.HardyHigh.Row0131Part12
import Fujii.HardyHigh.Row0131Part13
import Fujii.HardyHigh.Row0131Part14
import Fujii.HardyHigh.Row0131Part15
import Fujii.HardyHigh.Row0131Part16
import Fujii.HardyHigh.Row0131Part17
import Fujii.HardyHigh.Row0131Part18
import Fujii.HardyHigh.Row0131Part19
import Fujii.HardyHigh.Row0131Part20
import Fujii.HardyHigh.Row0131Part21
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
  ⟨highNodesPart00, Row0131Part00.lo⟩,
  ⟨highNodesPart01, Row0131Part01.lo⟩,
  ⟨highNodesPart02, Row0131Part02.lo⟩,
  ⟨highNodesPart03, Row0131Part03.lo⟩,
  ⟨highNodesPart04, Row0131Part04.lo⟩,
  ⟨highNodesPart05, Row0131Part05.lo⟩,
  ⟨highNodesPart06, Row0131Part06.lo⟩,
  ⟨highNodesPart07, Row0131Part07.lo⟩,
  ⟨highNodesPart08, Row0131Part08.lo⟩,
  ⟨highNodesPart09, Row0131Part09.lo⟩,
  ⟨highNodesPart10, Row0131Part10.lo⟩,
  ⟨highNodesPart11, Row0131Part11.lo⟩,
  ⟨highNodesPart12, Row0131Part12.lo⟩,
  ⟨highNodesPart13, Row0131Part13.lo⟩,
  ⟨highNodesPart14, Row0131Part14.lo⟩,
  ⟨highNodesPart15, Row0131Part15.lo⟩,
  ⟨highNodesPart16, Row0131Part16.lo⟩,
  ⟨highNodesPart17, Row0131Part17.lo⟩,
  ⟨highNodesPart18, Row0131Part18.lo⟩,
  ⟨highNodesPart19, Row0131Part19.lo⟩,
  ⟨highNodesPart20, Row0131Part20.lo⟩,
  ⟨highNodesPart21, Row0131Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xd21a6a5db6a5c71583d134015c9d33554fef11bcb6881db7f4897326b58a0e6c4aecec36a0d551bd220c26b68c4924149236480365ac7671b3aaa43f20d6a0a0daff24547e457ef4d10f4733d0674a2e68f626c667ba6458114a399dc04889fb58b863c40d127d2afd1e2e189ba1973fbd6a31d0af4a8115de835d810c3cb8135434367a198a7ca23d4425289fb7e18b6926179c6f4e6d8df1858f425d78b2314766ae5196fb210074fab2631a76eb592f2e68de374f1063b0a69ddf9932873e6cb3f5712c06657c55f5a4511731a3e878bed7d2247380f40b2ad1b9439998b87d4f9d97f094cd8222de98bf1d82ca8f60a31b476a2187aaa2ee66b72067add11bfc3851e78c9986bcb9c01422e683d1dd29751258aa75bf6b6f590a20c3ce72770b056a0edb9664819ae4d11fbbbde7f8c3fe9aec0329f266f96a4fc785dc32491a45c1af44f0bfefaa592bdf6b022076a4810d5bd37f49f525ccf2850eb9e6d8e365776189fda21bf0f47b01ab8c7e1004c2b5fe4b484a73ec9d34d749beba98dfe0ca6f8424cd28dbf83f418c85a72ef462ad97cef62b0d9835401861575e8141206a99c6f4e4a6f900bcb6e8dd887f (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0131Part00.lo_sum,
    Row0131Part01.lo_sum,
    Row0131Part02.lo_sum,
    Row0131Part03.lo_sum,
    Row0131Part04.lo_sum,
    Row0131Part05.lo_sum,
    Row0131Part06.lo_sum,
    Row0131Part07.lo_sum,
    Row0131Part08.lo_sum,
    Row0131Part09.lo_sum,
    Row0131Part10.lo_sum,
    Row0131Part11.lo_sum,
    Row0131Part12.lo_sum,
    Row0131Part13.lo_sum,
    Row0131Part14.lo_sum,
    Row0131Part15.lo_sum,
    Row0131Part16.lo_sum,
    Row0131Part17.lo_sum,
    Row0131Part18.lo_sum,
    Row0131Part19.lo_sum,
    Row0131Part20.lo_sum,
    Row0131Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0131Part00.hi⟩,
  ⟨highNodesPart01, Row0131Part01.hi⟩,
  ⟨highNodesPart02, Row0131Part02.hi⟩,
  ⟨highNodesPart03, Row0131Part03.hi⟩,
  ⟨highNodesPart04, Row0131Part04.hi⟩,
  ⟨highNodesPart05, Row0131Part05.hi⟩,
  ⟨highNodesPart06, Row0131Part06.hi⟩,
  ⟨highNodesPart07, Row0131Part07.hi⟩,
  ⟨highNodesPart08, Row0131Part08.hi⟩,
  ⟨highNodesPart09, Row0131Part09.hi⟩,
  ⟨highNodesPart10, Row0131Part10.hi⟩,
  ⟨highNodesPart11, Row0131Part11.hi⟩,
  ⟨highNodesPart12, Row0131Part12.hi⟩,
  ⟨highNodesPart13, Row0131Part13.hi⟩,
  ⟨highNodesPart14, Row0131Part14.hi⟩,
  ⟨highNodesPart15, Row0131Part15.hi⟩,
  ⟨highNodesPart16, Row0131Part16.hi⟩,
  ⟨highNodesPart17, Row0131Part17.hi⟩,
  ⟨highNodesPart18, Row0131Part18.hi⟩,
  ⟨highNodesPart19, Row0131Part19.hi⟩,
  ⟨highNodesPart20, Row0131Part20.hi⟩,
  ⟨highNodesPart21, Row0131Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xd21a6a5db6a5c71583d134015c9d33554fef11bcb6881db7f4897326b58a0e6c4aecec36a0d551bd220c26b68c4924149236480365ac7671b3aaa43f20d6a0a0daff24547e457ef4d10f4733d0674a2e68f626c667ba6458114a399dc04889fb58b863c40d127d2afd1e2e189ba1973fbd6a31d0af4a8115de835d810c3cb8135434367a198a7ca23d4425289fb7e18b6926179c6f4e6d8df1858f425d78b2314766ae5196fb210074fab2631a76eb592f2e68de374f1063b0a69ddf9932873e6cb3f5712c06657c55f5a4511731a3e878bed7d2247380f40b2ad1b9439998b87d4f9d97f094cd8222de98bf1d82ca8f60a31b476a2187aaa2ee66b72067add11bfc3851e78c9986bcb9c01422e683d1dd29751258aa75bf6b6f590a20c3ce72770b056a0edb9664819ae4d11fbbbde7f8c3fe9aec0329f266f96a4fc785dc32491a45c1af44f0bfefaa592bdf6b022076a4810d5bd37f49f525ccf2850eb9e6d8e365776189fda21bf0f47b01ab8c7e1004c2b5fe4b484a73ec9d34d749beba98dfe0ca6f8424cd28dbf83f418c85a72ef462ad97cef62b0d9835401861575e8141206a99c6f4e4a6f900bcb6e8dd8884 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0131Part00.hi_sum,
    Row0131Part01.hi_sum,
    Row0131Part02.hi_sum,
    Row0131Part03.hi_sum,
    Row0131Part04.hi_sum,
    Row0131Part05.hi_sum,
    Row0131Part06.hi_sum,
    Row0131Part07.hi_sum,
    Row0131Part08.hi_sum,
    Row0131Part09.hi_sum,
    Row0131Part10.hi_sum,
    Row0131Part11.hi_sum,
    Row0131Part12.hi_sum,
    Row0131Part13.hi_sum,
    Row0131Part14.hi_sum,
    Row0131Part15.hi_sum,
    Row0131Part16.hi_sum,
    Row0131Part17.hi_sum,
    Row0131Part18.hi_sum,
    Row0131Part19.hi_sum,
    Row0131Part20.hi_sum,
    Row0131Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (130 : Fin 1000) = true := by
  have hlo : (rowAt (130 : Fin 1000).val).lo = 0xd21a6a5db6a5c71583d134015c9d33554fef11bcb6881db7f4897326b58a0e6c4aecec36a0d551bd220c26b68c4924149236480365ac7671b3aaa43f20d6a0a0daff24547e457ef4d10f4733d0674a2e68f626c667ba6458114a399dc04889fb58b863c40d127d2afd1e2e189ba1973fbd6a31d0af4a8115de835d810c3cb8135434367a198a7ca23d4425289fb7e18b6926179c6f4e6d8df1858f425d78b2314766ae5196fb210074fab2631a76eb592f2e68de374f1063b0a69ddf9932873e6cb3f5712c06657c55f5a4511731a3e878bed7d2247380f40b2ad1b9439998b87d4f9d97f094cd8222de98bf1d82ca8f60a31b476a2187aaa2ee66b72067add11bfc3851e78c9986bcb9c01422e683d1dd29751258aa75bf6b6f590a20c3ce72770b056a0edb9664819ae4d11fbbbde7f8c3fe9aec0329f266f96a4fc785dc32491a45c1af44f0bfefaa592bdf6b022076a4810d5bd37f49f525ccf2850eb9e6d8e365776189fda21bf0f47b01ab8c7e1004c2b5fe4b484a73ec9d34d749beba98dfe0ca6f8424cd28dbf83f418c85a72ef462ad97cef62b0d9835401861575e8141206a99c6f4e4a6f900bcb6e8dd887f := by decide +kernel
  have hden : bracketDen (focusAt (130 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xd21a6a5db6a5c71583d134015c9d33554fef11bcb6881db7f4897326b58a0e6c4aecec36a0d551bd220c26b68c4924149236480365ac7671b3aaa43f20d6a0a0daff24547e457ef4d10f4733d0674a2e68f626c667ba6458114a399dc04889fb58b863c40d127d2afd1e2e189ba1973fbd6a31d0af4a8115de835d810c3cb8135434367a198a7ca23d4425289fb7e18b6926179c6f4e6d8df1858f425d78b2314766ae5196fb210074fab2631a76eb592f2e68de374f1063b0a69ddf9932873e6cb3f5712c06657c55f5a4511731a3e878bed7d2247380f40b2ad1b9439998b87d4f9d97f094cd8222de98bf1d82ca8f60a31b476a2187aaa2ee66b72067add11bfc3851e78c9986bcb9c01422e683d1dd29751258aa75bf6b6f590a20c3ce72770b056a0edb9664819ae4d11fbbbde7f8c3fe9aec0329f266f96a4fc785dc32491a45c1af44f0bfefaa592bdf6b022076a4810d5bd37f49f525ccf2850eb9e6d8e365776189fda21bf0f47b01ab8c7e1004c2b5fe4b484a73ec9d34d749beba98dfe0ca6f8424cd28dbf83f418c85a72ef462ad97cef62b0d9835401861575e8141206a99c6f4e4a6f900bcb6e8dd887f : ℤ) + 5 = 0xd21a6a5db6a5c71583d134015c9d33554fef11bcb6881db7f4897326b58a0e6c4aecec36a0d551bd220c26b68c4924149236480365ac7671b3aaa43f20d6a0a0daff24547e457ef4d10f4733d0674a2e68f626c667ba6458114a399dc04889fb58b863c40d127d2afd1e2e189ba1973fbd6a31d0af4a8115de835d810c3cb8135434367a198a7ca23d4425289fb7e18b6926179c6f4e6d8df1858f425d78b2314766ae5196fb210074fab2631a76eb592f2e68de374f1063b0a69ddf9932873e6cb3f5712c06657c55f5a4511731a3e878bed7d2247380f40b2ad1b9439998b87d4f9d97f094cd8222de98bf1d82ca8f60a31b476a2187aaa2ee66b72067add11bfc3851e78c9986bcb9c01422e683d1dd29751258aa75bf6b6f590a20c3ce72770b056a0edb9664819ae4d11fbbbde7f8c3fe9aec0329f266f96a4fc785dc32491a45c1af44f0bfefaa592bdf6b022076a4810d5bd37f49f525ccf2850eb9e6d8e365776189fda21bf0f47b01ab8c7e1004c2b5fe4b484a73ec9d34d749beba98dfe0ca6f8424cd28dbf83f418c85a72ef462ad97cef62b0d9835401861575e8141206a99c6f4e4a6f900bcb6e8dd8884 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0131 :
    betaHardy (catalogLo (130 : Fin 1000)) * betaHardy (catalogHi (130 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
