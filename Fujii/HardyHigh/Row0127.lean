import Fujii.HardyHigh.Row0127Part00
import Fujii.HardyHigh.Row0127Part01
import Fujii.HardyHigh.Row0127Part02
import Fujii.HardyHigh.Row0127Part03
import Fujii.HardyHigh.Row0127Part04
import Fujii.HardyHigh.Row0127Part05
import Fujii.HardyHigh.Row0127Part06
import Fujii.HardyHigh.Row0127Part07
import Fujii.HardyHigh.Row0127Part08
import Fujii.HardyHigh.Row0127Part09
import Fujii.HardyHigh.Row0127Part10
import Fujii.HardyHigh.Row0127Part11
import Fujii.HardyHigh.Row0127Part12
import Fujii.HardyHigh.Row0127Part13
import Fujii.HardyHigh.Row0127Part14
import Fujii.HardyHigh.Row0127Part15
import Fujii.HardyHigh.Row0127Part16
import Fujii.HardyHigh.Row0127Part17
import Fujii.HardyHigh.Row0127Part18
import Fujii.HardyHigh.Row0127Part19
import Fujii.HardyHigh.Row0127Part20
import Fujii.HardyHigh.Row0127Part21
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
  ⟨highNodesPart00, Row0127Part00.lo⟩,
  ⟨highNodesPart01, Row0127Part01.lo⟩,
  ⟨highNodesPart02, Row0127Part02.lo⟩,
  ⟨highNodesPart03, Row0127Part03.lo⟩,
  ⟨highNodesPart04, Row0127Part04.lo⟩,
  ⟨highNodesPart05, Row0127Part05.lo⟩,
  ⟨highNodesPart06, Row0127Part06.lo⟩,
  ⟨highNodesPart07, Row0127Part07.lo⟩,
  ⟨highNodesPart08, Row0127Part08.lo⟩,
  ⟨highNodesPart09, Row0127Part09.lo⟩,
  ⟨highNodesPart10, Row0127Part10.lo⟩,
  ⟨highNodesPart11, Row0127Part11.lo⟩,
  ⟨highNodesPart12, Row0127Part12.lo⟩,
  ⟨highNodesPart13, Row0127Part13.lo⟩,
  ⟨highNodesPart14, Row0127Part14.lo⟩,
  ⟨highNodesPart15, Row0127Part15.lo⟩,
  ⟨highNodesPart16, Row0127Part16.lo⟩,
  ⟨highNodesPart17, Row0127Part17.lo⟩,
  ⟨highNodesPart18, Row0127Part18.lo⟩,
  ⟨highNodesPart19, Row0127Part19.lo⟩,
  ⟨highNodesPart20, Row0127Part20.lo⟩,
  ⟨highNodesPart21, Row0127Part21.lo⟩]

private theorem loVerified : Replay.verified high 0xccfdf3f03d2a87b12b2e0f995e07e084d89c56c6968e3ee2674d84bdaccc125e56eff26a23b486d1ab4ef24cc6b6de6a016db0fd71a5176a5e2ea2c4227c5c70e7cb1d9af38cf48318afb3dc17d786f19947cab902c65d910d84469b49f55fa0f1ae10bd57d91f73130dc63a97a4b89cf310411bcf7eb0925f659a07afd5bccd5b6c683c3baa58395ea94c611202b4c8bdd79230fe66e572db7f3e9a87ce85a78553ec9a869999418516de1b84d9391a80e5b75b538427c2e9ccc6497c8d22946c815accc513d1a89873ae881c037e53f73f57be5d072842b53a56d5f7b16c1dae295583d5e88af8ec7daba87d9532f6ecc1acfd5f8818610a8935694a851f87e9ebe5645d0b4c7bd727d93b29541c6fc671c9482b88e8f3ccf9a1ee83af8868136c24f86e82f28fa5e0784ef6073e861023869e65952daeefb79ced21162d493e784b066b08343b4bcdba38595c9273148533342d1df654549e04d5dceba8fa667b1a77f5af65365106e36fec262bf4b9e105b84fe4413b4e0b5cf82dddae37ee97222058f67e7bb630be662719354e821d2bd6db259660e95b064811dd9293b191d87881034e74000ad60257488c2b67 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0127Part00.lo_sum,
    Row0127Part01.lo_sum,
    Row0127Part02.lo_sum,
    Row0127Part03.lo_sum,
    Row0127Part04.lo_sum,
    Row0127Part05.lo_sum,
    Row0127Part06.lo_sum,
    Row0127Part07.lo_sum,
    Row0127Part08.lo_sum,
    Row0127Part09.lo_sum,
    Row0127Part10.lo_sum,
    Row0127Part11.lo_sum,
    Row0127Part12.lo_sum,
    Row0127Part13.lo_sum,
    Row0127Part14.lo_sum,
    Row0127Part15.lo_sum,
    Row0127Part16.lo_sum,
    Row0127Part17.lo_sum,
    Row0127Part18.lo_sum,
    Row0127Part19.lo_sum,
    Row0127Part20.lo_sum,
    Row0127Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0127Part00.hi⟩,
  ⟨highNodesPart01, Row0127Part01.hi⟩,
  ⟨highNodesPart02, Row0127Part02.hi⟩,
  ⟨highNodesPart03, Row0127Part03.hi⟩,
  ⟨highNodesPart04, Row0127Part04.hi⟩,
  ⟨highNodesPart05, Row0127Part05.hi⟩,
  ⟨highNodesPart06, Row0127Part06.hi⟩,
  ⟨highNodesPart07, Row0127Part07.hi⟩,
  ⟨highNodesPart08, Row0127Part08.hi⟩,
  ⟨highNodesPart09, Row0127Part09.hi⟩,
  ⟨highNodesPart10, Row0127Part10.hi⟩,
  ⟨highNodesPart11, Row0127Part11.hi⟩,
  ⟨highNodesPart12, Row0127Part12.hi⟩,
  ⟨highNodesPart13, Row0127Part13.hi⟩,
  ⟨highNodesPart14, Row0127Part14.hi⟩,
  ⟨highNodesPart15, Row0127Part15.hi⟩,
  ⟨highNodesPart16, Row0127Part16.hi⟩,
  ⟨highNodesPart17, Row0127Part17.hi⟩,
  ⟨highNodesPart18, Row0127Part18.hi⟩,
  ⟨highNodesPart19, Row0127Part19.hi⟩,
  ⟨highNodesPart20, Row0127Part20.hi⟩,
  ⟨highNodesPart21, Row0127Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0xccfdf3f03d2a87b12b2e0f995e07e084d89c56c6968e3ee2674d84bdaccc125e56eff26a23b486d1ab4ef24cc6b6de6a016db0fd71a5176a5e2ea2c4227c5c70e7cb1d9af38cf48318afb3dc17d786f19947cab902c65d910d84469b49f55fa0f1ae10bd57d91f73130dc63a97a4b89cf310411bcf7eb0925f659a07afd5bccd5b6c683c3baa58395ea94c611202b4c8bdd79230fe66e572db7f3e9a87ce85a78553ec9a869999418516de1b84d9391a80e5b75b538427c2e9ccc6497c8d22946c815accc513d1a89873ae881c037e53f73f57be5d072842b53a56d5f7b16c1dae295583d5e88af8ec7daba87d9532f6ecc1acfd5f8818610a8935694a851f87e9ebe5645d0b4c7bd727d93b29541c6fc671c9482b88e8f3ccf9a1ee83af8868136c24f86e82f28fa5e0784ef6073e861023869e65952daeefb79ced21162d493e784b066b08343b4bcdba38595c9273148533342d1df654549e04d5dceba8fa667b1a77f5af65365106e36fec262bf4b9e105b84fe4413b4e0b5cf82dddae37ee97222058f67e7bb630be662719354e821d2bd6db259660e95b064811dd9293b191d87881034e74000ad60257488c2b6c (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0127Part00.hi_sum,
    Row0127Part01.hi_sum,
    Row0127Part02.hi_sum,
    Row0127Part03.hi_sum,
    Row0127Part04.hi_sum,
    Row0127Part05.hi_sum,
    Row0127Part06.hi_sum,
    Row0127Part07.hi_sum,
    Row0127Part08.hi_sum,
    Row0127Part09.hi_sum,
    Row0127Part10.hi_sum,
    Row0127Part11.hi_sum,
    Row0127Part12.hi_sum,
    Row0127Part13.hi_sum,
    Row0127Part14.hi_sum,
    Row0127Part15.hi_sum,
    Row0127Part16.hi_sum,
    Row0127Part17.hi_sum,
    Row0127Part18.hi_sum,
    Row0127Part19.hi_sum,
    Row0127Part20.hi_sum,
    Row0127Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (126 : Fin 1000) = true := by
  have hlo : (rowAt (126 : Fin 1000).val).lo = 0xccfdf3f03d2a87b12b2e0f995e07e084d89c56c6968e3ee2674d84bdaccc125e56eff26a23b486d1ab4ef24cc6b6de6a016db0fd71a5176a5e2ea2c4227c5c70e7cb1d9af38cf48318afb3dc17d786f19947cab902c65d910d84469b49f55fa0f1ae10bd57d91f73130dc63a97a4b89cf310411bcf7eb0925f659a07afd5bccd5b6c683c3baa58395ea94c611202b4c8bdd79230fe66e572db7f3e9a87ce85a78553ec9a869999418516de1b84d9391a80e5b75b538427c2e9ccc6497c8d22946c815accc513d1a89873ae881c037e53f73f57be5d072842b53a56d5f7b16c1dae295583d5e88af8ec7daba87d9532f6ecc1acfd5f8818610a8935694a851f87e9ebe5645d0b4c7bd727d93b29541c6fc671c9482b88e8f3ccf9a1ee83af8868136c24f86e82f28fa5e0784ef6073e861023869e65952daeefb79ced21162d493e784b066b08343b4bcdba38595c9273148533342d1df654549e04d5dceba8fa667b1a77f5af65365106e36fec262bf4b9e105b84fe4413b4e0b5cf82dddae37ee97222058f67e7bb630be662719354e821d2bd6db259660e95b064811dd9293b191d87881034e74000ad60257488c2b67 := by decide +kernel
  have hden : bracketDen (focusAt (126 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0xccfdf3f03d2a87b12b2e0f995e07e084d89c56c6968e3ee2674d84bdaccc125e56eff26a23b486d1ab4ef24cc6b6de6a016db0fd71a5176a5e2ea2c4227c5c70e7cb1d9af38cf48318afb3dc17d786f19947cab902c65d910d84469b49f55fa0f1ae10bd57d91f73130dc63a97a4b89cf310411bcf7eb0925f659a07afd5bccd5b6c683c3baa58395ea94c611202b4c8bdd79230fe66e572db7f3e9a87ce85a78553ec9a869999418516de1b84d9391a80e5b75b538427c2e9ccc6497c8d22946c815accc513d1a89873ae881c037e53f73f57be5d072842b53a56d5f7b16c1dae295583d5e88af8ec7daba87d9532f6ecc1acfd5f8818610a8935694a851f87e9ebe5645d0b4c7bd727d93b29541c6fc671c9482b88e8f3ccf9a1ee83af8868136c24f86e82f28fa5e0784ef6073e861023869e65952daeefb79ced21162d493e784b066b08343b4bcdba38595c9273148533342d1df654549e04d5dceba8fa667b1a77f5af65365106e36fec262bf4b9e105b84fe4413b4e0b5cf82dddae37ee97222058f67e7bb630be662719354e821d2bd6db259660e95b064811dd9293b191d87881034e74000ad60257488c2b67 : ℤ) + 5 = 0xccfdf3f03d2a87b12b2e0f995e07e084d89c56c6968e3ee2674d84bdaccc125e56eff26a23b486d1ab4ef24cc6b6de6a016db0fd71a5176a5e2ea2c4227c5c70e7cb1d9af38cf48318afb3dc17d786f19947cab902c65d910d84469b49f55fa0f1ae10bd57d91f73130dc63a97a4b89cf310411bcf7eb0925f659a07afd5bccd5b6c683c3baa58395ea94c611202b4c8bdd79230fe66e572db7f3e9a87ce85a78553ec9a869999418516de1b84d9391a80e5b75b538427c2e9ccc6497c8d22946c815accc513d1a89873ae881c037e53f73f57be5d072842b53a56d5f7b16c1dae295583d5e88af8ec7daba87d9532f6ecc1acfd5f8818610a8935694a851f87e9ebe5645d0b4c7bd727d93b29541c6fc671c9482b88e8f3ccf9a1ee83af8868136c24f86e82f28fa5e0784ef6073e861023869e65952daeefb79ced21162d493e784b066b08343b4bcdba38595c9273148533342d1df654549e04d5dceba8fa667b1a77f5af65365106e36fec262bf4b9e105b84fe4413b4e0b5cf82dddae37ee97222058f67e7bb630be662719354e821d2bd6db259660e95b064811dd9293b191d87881034e74000ad60257488c2b6c by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0127 :
    betaHardy (catalogLo (126 : Fin 1000)) * betaHardy (catalogHi (126 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
