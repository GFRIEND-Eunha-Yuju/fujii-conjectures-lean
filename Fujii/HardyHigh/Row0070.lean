import Fujii.HardyHigh.Row0070Part00
import Fujii.HardyHigh.Row0070Part01
import Fujii.HardyHigh.Row0070Part02
import Fujii.HardyHigh.Row0070Part03
import Fujii.HardyHigh.Row0070Part04
import Fujii.HardyHigh.Row0070Part05
import Fujii.HardyHigh.Row0070Part06
import Fujii.HardyHigh.Row0070Part07
import Fujii.HardyHigh.Row0070Part08
import Fujii.HardyHigh.Row0070Part09
import Fujii.HardyHigh.Row0070Part10
import Fujii.HardyHigh.Row0070Part11
import Fujii.HardyHigh.Row0070Part12
import Fujii.HardyHigh.Row0070Part13
import Fujii.HardyHigh.Row0070Part14
import Fujii.HardyHigh.Row0070Part15
import Fujii.HardyHigh.Row0070Part16
import Fujii.HardyHigh.Row0070Part17
import Fujii.HardyHigh.Row0070Part18
import Fujii.HardyHigh.Row0070Part19
import Fujii.HardyHigh.Row0070Part20
import Fujii.HardyHigh.Row0070Part21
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
  ⟨highNodesPart00, Row0070Part00.lo⟩,
  ⟨highNodesPart01, Row0070Part01.lo⟩,
  ⟨highNodesPart02, Row0070Part02.lo⟩,
  ⟨highNodesPart03, Row0070Part03.lo⟩,
  ⟨highNodesPart04, Row0070Part04.lo⟩,
  ⟨highNodesPart05, Row0070Part05.lo⟩,
  ⟨highNodesPart06, Row0070Part06.lo⟩,
  ⟨highNodesPart07, Row0070Part07.lo⟩,
  ⟨highNodesPart08, Row0070Part08.lo⟩,
  ⟨highNodesPart09, Row0070Part09.lo⟩,
  ⟨highNodesPart10, Row0070Part10.lo⟩,
  ⟨highNodesPart11, Row0070Part11.lo⟩,
  ⟨highNodesPart12, Row0070Part12.lo⟩,
  ⟨highNodesPart13, Row0070Part13.lo⟩,
  ⟨highNodesPart14, Row0070Part14.lo⟩,
  ⟨highNodesPart15, Row0070Part15.lo⟩,
  ⟨highNodesPart16, Row0070Part16.lo⟩,
  ⟨highNodesPart17, Row0070Part17.lo⟩,
  ⟨highNodesPart18, Row0070Part18.lo⟩,
  ⟨highNodesPart19, Row0070Part19.lo⟩,
  ⟨highNodesPart20, Row0070Part20.lo⟩,
  ⟨highNodesPart21, Row0070Part21.lo⟩]

private theorem loVerified : Replay.verified high 0x7ff59bbdee49baa072219332e68f77ab020be2f9dabf3c85cd7942b8cd007b0c8f0727faaac7ed5e76213a32080817be383184bc79dd07daca9f89d61711f3b1d5670d2e94042f088db82c876495348bd5f21078f5565f75b2c55893229df3a4ced83c9b9ef82e62d0d6c1a523916932e8aca0251e6f36f5d47b836807b0cad5a8e044306caed5c9bf900151c2e2b415cb37cae9b63a90d5b2fb58afeaabb22069e094bedd30fefb756478c666c6ca84653d981f75e57833ae9e6e3615c2b9a999054bcb1045b43db53bc09b2d0ef3cbd9f60f32fc52b31ff3398e3a503dab0fab3b59d6c36e2d4a4b39dbc99338e3b26a0c370b26a9d54e6f9e12516d9f946704981ea41c8ed05903d49cd778383f2ab9557034626f7da02c0509aa14c7249cd3a02d5c57951054cf3308451fc718c5238c8b8a45107d0e8379825a696a7369d6ffca4458ab75c0416959d84bd42bd4b6af6b484221a7e559f32600e8ab56ecdc36cc691cfaa0d30b119449d981b385eb5b739a9bc1d2e515e4cc22ddec21a1a41c75632998bcfb560b2bd75e19028410da64d2297e4155a7a329b7df98a894a11f31501ee9dfe7f3c3762ebda2d564f4 (2^3456) 0 loBlocks := by
  simp only [loBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0070Part00.lo_sum,
    Row0070Part01.lo_sum,
    Row0070Part02.lo_sum,
    Row0070Part03.lo_sum,
    Row0070Part04.lo_sum,
    Row0070Part05.lo_sum,
    Row0070Part06.lo_sum,
    Row0070Part07.lo_sum,
    Row0070Part08.lo_sum,
    Row0070Part09.lo_sum,
    Row0070Part10.lo_sum,
    Row0070Part11.lo_sum,
    Row0070Part12.lo_sum,
    Row0070Part13.lo_sum,
    Row0070Part14.lo_sum,
    Row0070Part15.lo_sum,
    Row0070Part16.lo_sum,
    Row0070Part17.lo_sum,
    Row0070Part18.lo_sum,
    Row0070Part19.lo_sum,
    Row0070Part20.lo_sum,
    Row0070Part21.lo_sum⟩

private theorem loNodes : highNodes = (loBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, loBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private def hiBlocks : List Replay.Block := [
  ⟨highNodesPart00, Row0070Part00.hi⟩,
  ⟨highNodesPart01, Row0070Part01.hi⟩,
  ⟨highNodesPart02, Row0070Part02.hi⟩,
  ⟨highNodesPart03, Row0070Part03.hi⟩,
  ⟨highNodesPart04, Row0070Part04.hi⟩,
  ⟨highNodesPart05, Row0070Part05.hi⟩,
  ⟨highNodesPart06, Row0070Part06.hi⟩,
  ⟨highNodesPart07, Row0070Part07.hi⟩,
  ⟨highNodesPart08, Row0070Part08.hi⟩,
  ⟨highNodesPart09, Row0070Part09.hi⟩,
  ⟨highNodesPart10, Row0070Part10.hi⟩,
  ⟨highNodesPart11, Row0070Part11.hi⟩,
  ⟨highNodesPart12, Row0070Part12.hi⟩,
  ⟨highNodesPart13, Row0070Part13.hi⟩,
  ⟨highNodesPart14, Row0070Part14.hi⟩,
  ⟨highNodesPart15, Row0070Part15.hi⟩,
  ⟨highNodesPart16, Row0070Part16.hi⟩,
  ⟨highNodesPart17, Row0070Part17.hi⟩,
  ⟨highNodesPart18, Row0070Part18.hi⟩,
  ⟨highNodesPart19, Row0070Part19.hi⟩,
  ⟨highNodesPart20, Row0070Part20.hi⟩,
  ⟨highNodesPart21, Row0070Part21.hi⟩]

private theorem hiVerified : Replay.verified high 0x7ff59bbdee49baa072219332e68f77ab020be2f9dabf3c85cd7942b8cd007b0c8f0727faaac7ed5e76213a32080817be383184bc79dd07daca9f89d61711f3b1d5670d2e94042f088db82c876495348bd5f21078f5565f75b2c55893229df3a4ced83c9b9ef82e62d0d6c1a523916932e8aca0251e6f36f5d47b836807b0cad5a8e044306caed5c9bf900151c2e2b415cb37cae9b63a90d5b2fb58afeaabb22069e094bedd30fefb756478c666c6ca84653d981f75e57833ae9e6e3615c2b9a999054bcb1045b43db53bc09b2d0ef3cbd9f60f32fc52b31ff3398e3a503dab0fab3b59d6c36e2d4a4b39dbc99338e3b26a0c370b26a9d54e6f9e12516d9f946704981ea41c8ed05903d49cd778383f2ab9557034626f7da02c0509aa14c7249cd3a02d5c57951054cf3308451fc718c5238c8b8a45107d0e8379825a696a7369d6ffca4458ab75c0416959d84bd42bd4b6af6b484221a7e559f32600e8ab56ecdc36cc691cfaa0d30b119449d981b385eb5b739a9bc1d2e515e4cc22ddec21a1a41c75632998bcfb560b2bd75e19028410da64d2297e4155a7a329b7df98a894a11f31501ee9dfe7f3c3762ebda2d564f9 (2^3456) 0 hiBlocks := by
  simp only [hiBlocks, Replay.verified, highNodesPart00_len, highNodesPart01_len, highNodesPart02_len, highNodesPart03_len, highNodesPart04_len, highNodesPart05_len, highNodesPart06_len, highNodesPart07_len, highNodesPart08_len, highNodesPart09_len, highNodesPart10_len, highNodesPart11_len, highNodesPart12_len, highNodesPart13_len, highNodesPart14_len, highNodesPart15_len, highNodesPart16_len, highNodesPart17_len, highNodesPart18_len, highNodesPart19_len, highNodesPart20_len, highNodesPart21_len, Nat.zero_add, Nat.reduceAdd, and_true]
  exact ⟨Row0070Part00.hi_sum,
    Row0070Part01.hi_sum,
    Row0070Part02.hi_sum,
    Row0070Part03.hi_sum,
    Row0070Part04.hi_sum,
    Row0070Part05.hi_sum,
    Row0070Part06.hi_sum,
    Row0070Part07.hi_sum,
    Row0070Part08.hi_sum,
    Row0070Part09.hi_sum,
    Row0070Part10.hi_sum,
    Row0070Part11.hi_sum,
    Row0070Part12.hi_sum,
    Row0070Part13.hi_sum,
    Row0070Part14.hi_sum,
    Row0070Part15.hi_sum,
    Row0070Part16.hi_sum,
    Row0070Part17.hi_sum,
    Row0070Part18.hi_sum,
    Row0070Part19.hi_sum,
    Row0070Part20.hi_sum,
    Row0070Part21.hi_sum⟩

private theorem hiNodes : highNodes = (hiBlocks.map Replay.Block.nodes).flatten := by
  simp only [highNodes, hiBlocks, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]

private theorem check : pairCheck high highNodes (69 : Fin 1000) = true := by
  have hlo : (rowAt (69 : Fin 1000).val).lo = 0x7ff59bbdee49baa072219332e68f77ab020be2f9dabf3c85cd7942b8cd007b0c8f0727faaac7ed5e76213a32080817be383184bc79dd07daca9f89d61711f3b1d5670d2e94042f088db82c876495348bd5f21078f5565f75b2c55893229df3a4ced83c9b9ef82e62d0d6c1a523916932e8aca0251e6f36f5d47b836807b0cad5a8e044306caed5c9bf900151c2e2b415cb37cae9b63a90d5b2fb58afeaabb22069e094bedd30fefb756478c666c6ca84653d981f75e57833ae9e6e3615c2b9a999054bcb1045b43db53bc09b2d0ef3cbd9f60f32fc52b31ff3398e3a503dab0fab3b59d6c36e2d4a4b39dbc99338e3b26a0c370b26a9d54e6f9e12516d9f946704981ea41c8ed05903d49cd778383f2ab9557034626f7da02c0509aa14c7249cd3a02d5c57951054cf3308451fc718c5238c8b8a45107d0e8379825a696a7369d6ffca4458ab75c0416959d84bd42bd4b6af6b484221a7e559f32600e8ab56ecdc36cc691cfaa0d30b119449d981b385eb5b739a9bc1d2e515e4cc22ddec21a1a41c75632998bcfb560b2bd75e19028410da64d2297e4155a7a329b7df98a894a11f31501ee9dfe7f3c3762ebda2d564f4 := by decide +kernel
  have hden : bracketDen (focusAt (69 : Fin 1000)) = (2^3456 : ℤ) := by decide +kernel
  unfold pairCheck
  dsimp only
  rw [hlo, hden]
  rw [show (0x7ff59bbdee49baa072219332e68f77ab020be2f9dabf3c85cd7942b8cd007b0c8f0727faaac7ed5e76213a32080817be383184bc79dd07daca9f89d61711f3b1d5670d2e94042f088db82c876495348bd5f21078f5565f75b2c55893229df3a4ced83c9b9ef82e62d0d6c1a523916932e8aca0251e6f36f5d47b836807b0cad5a8e044306caed5c9bf900151c2e2b415cb37cae9b63a90d5b2fb58afeaabb22069e094bedd30fefb756478c666c6ca84653d981f75e57833ae9e6e3615c2b9a999054bcb1045b43db53bc09b2d0ef3cbd9f60f32fc52b31ff3398e3a503dab0fab3b59d6c36e2d4a4b39dbc99338e3b26a0c370b26a9d54e6f9e12516d9f946704981ea41c8ed05903d49cd778383f2ab9557034626f7da02c0509aa14c7249cd3a02d5c57951054cf3308451fc718c5238c8b8a45107d0e8379825a696a7369d6ffca4458ab75c0416959d84bd42bd4b6af6b484221a7e559f32600e8ab56ecdc36cc691cfaa0d30b119449d981b385eb5b739a9bc1d2e515e4cc22ddec21a1a41c75632998bcfb560b2bd75e19028410da64d2297e4155a7a329b7df98a894a11f31501ee9dfe7f3c3762ebda2d564f4 : ℤ) + 5 = 0x7ff59bbdee49baa072219332e68f77ab020be2f9dabf3c85cd7942b8cd007b0c8f0727faaac7ed5e76213a32080817be383184bc79dd07daca9f89d61711f3b1d5670d2e94042f088db82c876495348bd5f21078f5565f75b2c55893229df3a4ced83c9b9ef82e62d0d6c1a523916932e8aca0251e6f36f5d47b836807b0cad5a8e044306caed5c9bf900151c2e2b415cb37cae9b63a90d5b2fb58afeaabb22069e094bedd30fefb756478c666c6ca84653d981f75e57833ae9e6e3615c2b9a999054bcb1045b43db53bc09b2d0ef3cbd9f60f32fc52b31ff3398e3a503dab0fab3b59d6c36e2d4a4b39dbc99338e3b26a0c370b26a9d54e6f9e12516d9f946704981ea41c8ed05903d49cd778383f2ab9557034626f7da02c0509aa14c7249cd3a02d5c57951054cf3308451fc718c5238c8b8a45107d0e8379825a696a7369d6ffca4458ab75c0416959d84bd42bd4b6af6b484221a7e559f32600e8ab56ecdc36cc691cfaa0d30b119449d981b385eb5b739a9bc1d2e515e4cc22ddec21a1a41c75632998bcfb560b2bd75e19028410da64d2297e4155a7a329b7df98a894a11f31501ee9dfe7f3c3762ebda2d564f9 by decide +kernel]
  exact Bool.and_eq_true_iff.mpr ⟨
    Replay.endpoint_of_blocks high _ _ _ highNodes loBlocks loNodes loVerified
      (by decide +kernel),
    Replay.endpoint_of_blocks high _ _ _ highNodes hiBlocks hiNodes hiVerified
      (by decide +kernel)⟩

theorem hardy_sign_0070 :
    betaHardy (catalogLo (69 : Fin 1000)) * betaHardy (catalogHi (69 : Fin 1000)) < 0 :=
  high_sign_of_check highNodes highNodes_length highNodes_checked _ (by decide) check

end Fujii.HardyHigh
