import Fujii.TangencyBlockGammaLiteral.Constants
import Fujii.TangencyBlockGammaLiteral.RowBound

namespace Fujii.Tangency.BlockGamma.Literal

/-- Integer test for a proposed row at the frozen scale `2^272`. -/
def rowTest : ℕ → Row → Bool := test coefficients divisor logTwo logI

end Fujii.Tangency.BlockGamma.Literal
