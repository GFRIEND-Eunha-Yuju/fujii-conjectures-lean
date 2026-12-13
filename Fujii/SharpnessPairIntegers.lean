import Fujii.SharpnessPairPhase

/-! Integer checks for the two literal sharpnesses and the common signed witness. -/
namespace Fujii.SharpnessFine.PairBounds
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def unit : ℤ := 10^18
def realNum : ℤ := 500000000000000000
def wLow : ℤ := 20404423534000000000
def wHigh : ℤ := 20404424091000000000
def denLow : ℤ := 3635498299841854960348460268
def denHigh : ℤ := 3635498410504968743701205899

theorem denLow_checked : gammaRe realNum 0 wLow = denLow ∧ gammaIm realNum 0 wLow = 0 := by decide +kernel
theorem denHigh_checked : gammaRe realNum 0 wHigh = denHigh ∧ gammaIm realNum 0 wHigh = 0 := by decide +kernel

/-- `lo` starts the closed dyadic interval of width five numerator units.
`q / unit` is the coarser argument used only for Gamma. `turns` reduces the
angle at the common witness. `highTerm` is signed, including on the omitted tail. -/
structure PairRow where
  lo : ℤ
  q : ℤ
  lowCap : ℤ
  highTerm : ℤ
  turns : ℤ
  angle : ℤ
  deriving Inhabited

def bracketDen (focus : Bool) : ℤ := if focus then 2^3456 else 2^58

def geometryCheck (b : Bool) (r : PairRow) : Bool :=
  let d := bracketDen b
  decide (4*d ≤ r.lo ∧ r.lo+5 ≤ 1127*d ∧ 4*unit ≤ r.q ∧ r.q ≤ 60*wHigh ∧
    (r.q-10)*d ≤ r.lo*unit ∧ (r.lo+5)*unit ≤ (r.q+10)*d)

def normCapCheck (q w den cap : ℤ) : Bool :=
  let re := gammaRe realNum q w
  let im := gammaIm realNum q w
  decide (0 ≤ cap ∧ 16 * (re^2 + im^2) * unit^2 ≤ (cap*den)^2)

def phaseDen (d : ℤ) : ℤ := d*wHigh*logDen*piScale*angleDen

def phaseResidual (x d q n h : ℤ) : ℤ :=
  x*witness*wHigh*logDen*piScale*angleDen + q*logNum*d*piScale*angleDen -
  2*n*piNumerator*d*wHigh*logDen*angleDen - h*d*wHigh*logDen*piScale

def residualCheck (x d q n h : ℤ) : Bool :=
  decide (|phaseResidual x d q n h| * unit ≤ phaseDen d)

def angleCheck (r : PairRow) : Bool :=
  decide (|r.turns| ≤ 2^2530 ∧ |r.angle| ≤ 4*angleDen) &&
    residualCheck r.lo (bracketDen true) r.q r.turns r.angle &&
    residualCheck (r.lo+5) (bracketDen true) r.q r.turns r.angle

def dotCheck (r : PairRow) : Bool :=
  decide (r.highTerm * denHigh * fp ≤ -4 *
    (gammaRe realNum r.q wHigh * trigRe r.angle - gammaIm realNum r.q wHigh * trigIm r.angle) * unit)

def rowCheck (focus : Bool) (r : PairRow) : Bool :=
  geometryCheck focus r && normCapCheck r.q wLow denLow r.lowCap &&
    (if focus then angleCheck r && dotCheck r else normCapCheck r.q wHigh denHigh (-r.highTerm))

end Fujii.SharpnessFine.PairBounds
