import Fujii.HardyHigh.Row0081Part00
import Fujii.HardyHigh.Row0081Part01
import Fujii.HardyHigh.Row0081Part02
import Fujii.HardyHigh.Row0081Part03
import Fujii.HardyHigh.Row0081Part04
import Fujii.HardyHigh.Row0081Part05
import Fujii.HardyHigh.Row0081Part06
import Fujii.HardyHigh.Row0081Part07
import Fujii.HardyHigh.Row0081Part08
import Fujii.HardyHigh.Row0081Part09
import Fujii.HardyHigh.Row0081Part10
import Fujii.HardyHigh.Row0081Part11
import Fujii.HardyHigh.Row0081Part12
import Fujii.HardyHigh.Row0081Part13
import Fujii.HardyHigh.Row0081Part14
import Fujii.HardyHigh.Row0081Part15
import Fujii.HardyHigh.Row0081Part16
import Fujii.HardyHigh.Row0081Part17
import Fujii.HardyHigh.Row0081Part18
import Fujii.HardyHigh.Row0081Part19
import Fujii.HardyHigh.Row0081Part20
import Fujii.HardyHigh.Row0081Part21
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
  ⟨highNodesPart00, Row0081Part00.lo⟩,
  ⟨highNodesPart01, Row0081Part01.lo⟩,
  ⟨highNodesPart02, Row0081Part02.lo⟩,
  ⟨highNodesPart03, Row0081Part03.lo⟩,
  ⟨highNodesPart04, Row0081Part04.lo⟩,
  ⟨highNodesPart05, Row0081Part05.lo⟩,
  ⟨highNodesPart06, Row0081Part06.lo⟩,
  ⟨highNodesPart07, Row0081Part07.lo⟩,
  ⟨highNodesPart08, Row0081Part08.lo⟩,
  ⟨highNodesPart09, Row0081Part09.lo⟩,
  ⟨highNodesPart10, Row0081Part10.lo⟩,
  ⟨highNodesPart11, Row0081Part11.lo⟩,
  ⟨highNodesPart12, Row0081Part12.lo⟩,
  ⟨highNodesPart13, Row0081Part13.lo⟩,
  ⟨highNodesPart14, Row0081Part14.lo⟩,
  ⟨highNodesPart15, Row0081Part15.lo⟩,
  ⟨highNodesPart16, Row0081Part16.lo⟩,
  ⟨highNodesPart17, Row0081Part17.lo⟩,
  ⟨highNodesPart18, Row0081Part18.lo⟩,
  ⟨highNodesPart19, Row0081Part19.lo⟩,
  ⟨highNodesPart20, Row0081Part20.lo⟩,
  ⟨highNodesPart21, Row0081Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x8f543d74b1948bbb18a58d78800004a99d3949de001f3523a0a0034dfdc5cf2b40177d139587cbdb966e8331d5071e4bb6cf00e0ced1d5d482498d6a693876807523e934e3fd6f66977599d4594da3dcf651da495a3e82a24100f41a617caa89105782c2a08fc8f444207065d4d8e6b64a0f43ffd4e9d41dac5b8888611062315539b7a419da5174c27cf2669b92d9858b261e306097c32839d30755a4fbc95fc1f0f76d1bbe4696212396b1e77ff30b455e61499313882c6c7a50b3d9ced5b3174c0d022e77fd99b758432632ebac46a0836d449a696d998c31b1661f0f523bea43cde5996676bd393593bdb9b3baae4697b0e4254dd5ab16afd9e3ac05ac57d45024fc0645a4d6f8beec4ca24ebe55c93677fc9915fd4e0dcf1f20c0ae92d95b4b366fdce29139c3ce88c5444ebd69f76b250790317edcdb26c6198eeb6a4d217790fed13d002efc11dbe5569de352db01eae13f486fe45d32674612d3841ad8642c8a74755f9809333a94a77c7688bdb2edf42f491eb4d13d056b3d0e8650409d12dec7715b6a796f763a0736697b5b6c7a68c9c23c3d5e3aa4474a261ab8e783a441aa302e422fd8843e9db1fdc8af (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0081Part00.lo_sum,
    Row0081Part01.lo_sum,
    Row0081Part02.lo_sum,
    Row0081Part03.lo_sum,
    Row0081Part04.lo_sum,
    Row0081Part05.lo_sum,
    Row0081Part06.lo_sum,
    Row0081Part07.lo_sum,
    Row0081Part08.lo_sum,
    Row0081Part09.lo_sum,
    Row0081Part10.lo_sum,
    Row0081Part11.lo_sum,
    Row0081Part12.lo_sum,
    Row0081Part13.lo_sum,
    Row0081Part14.lo_sum,
    Row0081Part15.lo_sum,
    Row0081Part16.lo_sum,
    Row0081Part17.lo_sum,
    Row0081Part18.lo_sum,
    Row0081Part19.lo_sum,
    Row0081Part20.lo_sum,
    Row0081Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0081Part00.hi⟩,
  ⟨highNodesPart01, Row0081Part01.hi⟩,
  ⟨highNodesPart02, Row0081Part02.hi⟩,
  ⟨highNodesPart03, Row0081Part03.hi⟩,
  ⟨highNodesPart04, Row0081Part04.hi⟩,
  ⟨highNodesPart05, Row0081Part05.hi⟩,
  ⟨highNodesPart06, Row0081Part06.hi⟩,
  ⟨highNodesPart07, Row0081Part07.hi⟩,
  ⟨highNodesPart08, Row0081Part08.hi⟩,
  ⟨highNodesPart09, Row0081Part09.hi⟩,
  ⟨highNodesPart10, Row0081Part10.hi⟩,
  ⟨highNodesPart11, Row0081Part11.hi⟩,
  ⟨highNodesPart12, Row0081Part12.hi⟩,
  ⟨highNodesPart13, Row0081Part13.hi⟩,
  ⟨highNodesPart14, Row0081Part14.hi⟩,
  ⟨highNodesPart15, Row0081Part15.hi⟩,
  ⟨highNodesPart16, Row0081Part16.hi⟩,
  ⟨highNodesPart17, Row0081Part17.hi⟩,
  ⟨highNodesPart18, Row0081Part18.hi⟩,
  ⟨highNodesPart19, Row0081Part19.hi⟩,
  ⟨highNodesPart20, Row0081Part20.hi⟩,
  ⟨highNodesPart21, Row0081Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x8f543d74b1948bbb18a58d78800004a99d3949de001f3523a0a0034dfdc5cf2b40177d139587cbdb966e8331d5071e4bb6cf00e0ced1d5d482498d6a693876807523e934e3fd6f66977599d4594da3dcf651da495a3e82a24100f41a617caa89105782c2a08fc8f444207065d4d8e6b64a0f43ffd4e9d41dac5b8888611062315539b7a419da5174c27cf2669b92d9858b261e306097c32839d30755a4fbc95fc1f0f76d1bbe4696212396b1e77ff30b455e61499313882c6c7a50b3d9ced5b3174c0d022e77fd99b758432632ebac46a0836d449a696d998c31b1661f0f523bea43cde5996676bd393593bdb9b3baae4697b0e4254dd5ab16afd9e3ac05ac57d45024fc0645a4d6f8beec4ca24ebe55c93677fc9915fd4e0dcf1f20c0ae92d95b4b366fdce29139c3ce88c5444ebd69f76b250790317edcdb26c6198eeb6a4d217790fed13d002efc11dbe5569de352db01eae13f486fe45d32674612d3841ad8642c8a74755f9809333a94a77c7688bdb2edf42f491eb4d13d056b3d0e8650409d12dec7715b6a796f763a0736697b5b6c7a68c9c23c3d5e3aa4474a261ab8e783a441aa302e422fd8843e9db1fdc8b4 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0081Part00.hi_sum,
    Row0081Part01.hi_sum,
    Row0081Part02.hi_sum,
    Row0081Part03.hi_sum,
    Row0081Part04.hi_sum,
    Row0081Part05.hi_sum,
    Row0081Part06.hi_sum,
    Row0081Part07.hi_sum,
    Row0081Part08.hi_sum,
    Row0081Part09.hi_sum,
    Row0081Part10.hi_sum,
    Row0081Part11.hi_sum,
    Row0081Part12.hi_sum,
    Row0081Part13.hi_sum,
    Row0081Part14.hi_sum,
    Row0081Part15.hi_sum,
    Row0081Part16.hi_sum,
    Row0081Part17.hi_sum,
    Row0081Part18.hi_sum,
    Row0081Part19.hi_sum,
    Row0081Part20.hi_sum,
    Row0081Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (80 : Fin 1000) = true := by
  have hlo : (rowAt (80 : Fin 1000).val).lo = 0x8f543d74b1948bbb18a58d78800004a99d3949de001f3523a0a0034dfdc5cf2b40177d139587cbdb966e8331d5071e4bb6cf00e0ced1d5d482498d6a693876807523e934e3fd6f66977599d4594da3dcf651da495a3e82a24100f41a617caa89105782c2a08fc8f444207065d4d8e6b64a0f43ffd4e9d41dac5b8888611062315539b7a419da5174c27cf2669b92d9858b261e306097c32839d30755a4fbc95fc1f0f76d1bbe4696212396b1e77ff30b455e61499313882c6c7a50b3d9ced5b3174c0d022e77fd99b758432632ebac46a0836d449a696d998c31b1661f0f523bea43cde5996676bd393593bdb9b3baae4697b0e4254dd5ab16afd9e3ac05ac57d45024fc0645a4d6f8beec4ca24ebe55c93677fc9915fd4e0dcf1f20c0ae92d95b4b366fdce29139c3ce88c5444ebd69f76b250790317edcdb26c6198eeb6a4d217790fed13d002efc11dbe5569de352db01eae13f486fe45d32674612d3841ad8642c8a74755f9809333a94a77c7688bdb2edf42f491eb4d13d056b3d0e8650409d12dec7715b6a796f763a0736697b5b6c7a68c9c23c3d5e3aa4474a261ab8e783a441aa302e422fd8843e9db1fdc8af := by decide +kernel
  have hden : bracketDen (focusAt (80 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x8f543d74b1948bbb18a58d78800004a99d3949de001f3523a0a0034dfdc5cf2b40177d139587cbdb966e8331d5071e4bb6cf00e0ced1d5d482498d6a693876807523e934e3fd6f66977599d4594da3dcf651da495a3e82a24100f41a617caa89105782c2a08fc8f444207065d4d8e6b64a0f43ffd4e9d41dac5b8888611062315539b7a419da5174c27cf2669b92d9858b261e306097c32839d30755a4fbc95fc1f0f76d1bbe4696212396b1e77ff30b455e61499313882c6c7a50b3d9ced5b3174c0d022e77fd99b758432632ebac46a0836d449a696d998c31b1661f0f523bea43cde5996676bd393593bdb9b3baae4697b0e4254dd5ab16afd9e3ac05ac57d45024fc0645a4d6f8beec4ca24ebe55c93677fc9915fd4e0dcf1f20c0ae92d95b4b366fdce29139c3ce88c5444ebd69f76b250790317edcdb26c6198eeb6a4d217790fed13d002efc11dbe5569de352db01eae13f486fe45d32674612d3841ad8642c8a74755f9809333a94a77c7688bdb2edf42f491eb4d13d056b3d0e8650409d12dec7715b6a796f763a0736697b5b6c7a68c9c23c3d5e3aa4474a261ab8e783a441aa302e422fd8843e9db1fdc8af : ℤ) + 5 = 0x8f543d74b1948bbb18a58d78800004a99d3949de001f3523a0a0034dfdc5cf2b40177d139587cbdb966e8331d5071e4bb6cf00e0ced1d5d482498d6a693876807523e934e3fd6f66977599d4594da3dcf651da495a3e82a24100f41a617caa89105782c2a08fc8f444207065d4d8e6b64a0f43ffd4e9d41dac5b8888611062315539b7a419da5174c27cf2669b92d9858b261e306097c32839d30755a4fbc95fc1f0f76d1bbe4696212396b1e77ff30b455e61499313882c6c7a50b3d9ced5b3174c0d022e77fd99b758432632ebac46a0836d449a696d998c31b1661f0f523bea43cde5996676bd393593bdb9b3baae4697b0e4254dd5ab16afd9e3ac05ac57d45024fc0645a4d6f8beec4ca24ebe55c93677fc9915fd4e0dcf1f20c0ae92d95b4b366fdce29139c3ce88c5444ebd69f76b250790317edcdb26c6198eeb6a4d217790fed13d002efc11dbe5569de352db01eae13f486fe45d32674612d3841ad8642c8a74755f9809333a94a77c7688bdb2edf42f491eb4d13d056b3d0e8650409d12dec7715b6a796f763a0736697b5b6c7a68c9c23c3d5e3aa4474a261ab8e783a441aa302e422fd8843e9db1fdc8b4 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0081 :
    betaHardy (catalogLo (80 : Fin 1000)) * betaHardy (catalogHi (80 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
