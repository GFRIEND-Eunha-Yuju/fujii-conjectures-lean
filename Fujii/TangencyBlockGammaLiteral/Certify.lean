import Fujii.TangencyBlockGammaLiteral.Anchors
import Fujii.TangencyBlockGammaLiteral.RowTest

/-! The only per-height inputs are integer witnesses. The shared 256-sample error is proved once. -/

namespace Fujii.Tangency.BlockGamma.Literal

/-- Identify a retained positive row with its literal integer pair. -/
theorem rowTest_sound (j : ℕ) (hpos : j ≠ 0) (hj : j < 8193) (r : Row) (hc : rowTest j r) :
    dyadicNode j = r.center :=
  test_sound divisor_pos logTwo_error logI_error hpos hj (common_interpolant_error hj) r hc

end Fujii.Tangency.BlockGamma.Literal
