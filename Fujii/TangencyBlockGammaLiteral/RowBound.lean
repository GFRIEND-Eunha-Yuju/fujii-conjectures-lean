import Fujii.TangencyBlockGammaLiteral.Polynomial

/-! Propagate a checked winding-product logarithm and the certified interpolant to the integer
rounding cell for a retained positive-height node. -/

open Complex Finset
namespace Fujii.Tangency.BlockGamma.Literal

/-- Binary normalizing exponent, Gaussian fixed-point logarithm, and proposed dyadic center. -/
structure Row where
  exponent : ℕ
  normalizedLog : ZC
  center : ZC
  deriving Inhabited

/-- The shift correction, converted from 384 to 2944 fractional bits. -/
def restored (e c : ℕ) (small : ZC) (l2 li : ℤ) : ZC :=
  plus (scale (2^2560) small) (((e:ℤ)-8184)*l2, (c:ℤ)*li)

def numerator (cs : List ℤ) (h : ℕ) (l2 li : ℤ) (j c : ℕ) (r : Row) : ZC :=
  minus (evalInt (0,j) cs) (scale h (restored r.exponent c r.normalizedLog l2 li))

/-- The allowance `h * 2^2638` pays twice the reference error at scale `h * 2^2944`. -/
def marginTest (h : ℕ) (x n : ℤ) : Bool :=
  decide (|x - n*h*2^2672| + (h:ℤ)*2^2638 < (h:ℤ)*2^2671)

/-- Nontranscendental check of a row, using the first-quadrant product to fix the logarithm. -/
def test (cs : List ℤ) (h : ℕ) (l2 li : ℤ) (j : ℕ) (r : Row) : Bool :=
  let prod := windingProduct j 2046
  let w := numerator cs h l2 li j prod.2 r
  decide (r.exponent ≤ 65536) && logTest lowScale 128 (2^18) (2^r.exponent) prod.1 r.normalizedLog &&
    marginTest h w.1 r.center.1 && marginTest h w.2 r.center.2

set_option exponentiation.threshold 4096
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000

attribute [local irreducible] windingProduct

private theorem windingCount_le (j n : ℕ) : (windingProduct j n).2 ≤ n :=
  (windingProduct_spec j n).2.2.1

private theorem low_log_error {d : ℕ} {u a : ZC} (hc : logTest lowScale 128 (2^18) d u a) :
    ‖log (atScale d u) - atScale lowScale a‖ ≤ 1/(2:ℝ)^364 :=
  (logTest_sound hc).trans (by norm_num [lowScale])

private theorem restored_value (e c : ℕ) (small : ZC) (l2 li : ℤ) :
    atScale bigScale (restored e c small l2 li) = atScale lowScale small +
      ((e:ℂ)-8184)*atScale bigScale (l2,0) + (c:ℂ)*atScale bigScale (0,li) := by
  simp only [atScale, restored, val_plus, val_scale]
  simp only [val, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_zero, zero_mul, add_zero, zero_add]
  dsimp only [bigScale, lowScale]
  push_cast
  ring

private theorem numerator_value (cs : List ℤ) {h : ℕ} (hh : 0 < h) (l2 li : ℤ) (j c : ℕ) (r : Row) :
    atScale (h*bigScale) (numerator cs h l2 li j c r) =
      atScale (h*bigScale) (evalInt (0,j) cs) - atScale bigScale (restored r.exponent c r.normalizedLog l2 li) := by
  simp only [atScale, numerator, val_minus, val_scale, Int.cast_natCast, Nat.cast_mul]
  field_simp [show (h:ℂ) ≠ 0 by exact_mod_cast hh.ne']

/-- The complex reference differs from the checked fixed-point center by at most `2⁻³⁰⁷`. -/
theorem reference_error_of_checks {cs : List ℤ} {h : ℕ} (hh : 0 < h) {l2 li : ℤ}
    (h2 : ‖(Real.log 2:ℂ)-atScale bigScale (l2,0)‖ ≤ 1/(2:ℝ)^2916)
    (hI : ‖log I-atScale bigScale (0,li)‖ ≤ 1/(2:ℝ)^2916)
    {j : ℕ} (hj : j ≠ 0)
    (hp : ‖(∑ i ∈ range 256, lagrangeCoeff (range 256) anchor i (vertical 2049 ((j:ℝ)/16)) *
        (Real.log ((1792+2*i).factorial:ℝ):ℂ)) - atScale (h*bigScale) (evalInt (0,j) cs)‖ ≤ 1/(2:ℝ)^341)
    (r : Row) (he : r.exponent ≤ 65536)
    (hlog : logTest lowScale 128 (2^18) (2^r.exponent) (windingProduct j 2046).1 r.normalizedLog) :
    ‖referenceNode j - atScale (h*bigScale) (numerator cs h l2 li j (windingProduct j 2046).2 r)‖ ≤ 1/(2:ℝ)^307 := by
  let u := (windingProduct j 2046).1
  let c := (windingProduct j 2046).2
  let e := r.exponent
  have hc : c ≤ 2046 := windingCount_le j 2046
  have hcoef : ‖(e:ℂ) - 8184‖ ≤ 65536 := by
    rw [show (e:ℂ) - 8184 = (((e:ℝ)-8184:ℝ):ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have he' : (e:ℝ) ≤ 65536 := by exact_mod_cast he
    constructor <;> linarith [show 0 ≤ (e:ℝ) by positivity]
  have hc' : ‖(c:ℂ)‖ ≤ 2046 := by rw [Complex.norm_natCast]; exact_mod_cast hc
  have hs := shift_sum_eq j 2046 e
  change ∑ k ∈ range 2046, log (vertical 3 ((j:ℝ)/16)+k) = log (atScale (2^e) u) +
        ((e:ℂ)-4*(2046:ℂ))*(Real.log 2:ℂ) + (c:ℂ)*log I at hs
  rw [show 4*(2046:ℂ)=8184 by norm_num] at hs
  rw [referenceNode, ite_eq_right hj, approximation, numerator_value cs hh, hs, restored_value]
  have halg (A B U V x L L' y M M' : ℂ) :
      A - (U + x*L + y*M) - (B - (V + x*L' + y*M')) =
        ((A-B)-(U-V))-x*(L-L')-y*(M-M') := by ring
  rw [halg]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) le_rfl).trans
  apply (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans
  rw [norm_mul, norm_mul]
  have hU := low_log_error hlog
  apply (add_le_add (add_le_add (add_le_add hp hU)
    (mul_le_mul hcoef h2 (norm_nonneg _) (by norm_num)))
    (mul_le_mul hc' hI (norm_nonneg _) (by norm_num))).trans
  norm_num

private theorem marginTest_sound {h : ℕ} (hh : 0 < h) {x n : ℤ} (hm : marginTest h x n) :
    |(x:ℝ)/((h:ℝ)*bigScale) - (n:ℝ)/2^272| + 2*(1/(2:ℝ)^307) < (1/2 : ℝ)/2^272 := by
  have hx : |x - n*h*2^2672| + (h:ℤ)*2^2638 < (h:ℤ)*2^2671 := of_decide_eq_true hm
  have hr : |(x:ℝ)-(n:ℝ)*h*2^2672| + (h:ℝ)*2^2638 < (h:ℝ)*2^2671 := by exact_mod_cast hx
  let D : ℝ := (h:ℝ)*2^2944
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : (h:ℝ)*(bigScale:ℝ) = D := by simp only [D,bigScale,Nat.cast_pow, Nat.cast_ofNat]
  have hn : (n:ℝ)/2^272 = ((n:ℝ)*h*2^2672)/D := by dsimp [D]; field_simp [hh']
  rw [hd, hn, ← sub_div, abs_div, abs_of_pos hD]
  calc
    _ = (|(x:ℝ)-(n:ℝ)*h*2^2672| + (h:ℝ)*2^2638)/D := by
      rw [add_div]; congr 1; dsimp [D]; field_simp [hh']
    _ < ((h:ℝ)*2^2671)/D := (div_lt_div_iff_of_pos_right hD).mpr hr
    _ = _ := by dsimp [D]; field_simp [hh']

/-- Soundness of the integer cell test with arbitrary certified sample and logarithm data. -/
theorem test_sound {cs : List ℤ} {h : ℕ} (hh : 0 < h) {l2 li : ℤ}
    (h2 : ‖(Real.log 2:ℂ)-atScale bigScale (l2,0)‖ ≤ 1/(2:ℝ)^2916)
    (hI : ‖log I-atScale bigScale (0,li)‖ ≤ 1/(2:ℝ)^2916)
    {j : ℕ} (hpos : j ≠ 0) (hj : j < 8193)
    (hp : ‖(∑ i ∈ range 256, lagrangeCoeff (range 256) anchor i (vertical 2049 ((j:ℝ)/16)) *
        (Real.log ((1792+2*i).factorial:ℝ):ℂ)) - atScale (h*bigScale) (evalInt (0,j) cs)‖ ≤ 1/(2:ℝ)^341)
    (r : Row) (hc : test cs h l2 li j r) : dyadicNode j = r.center := by
  let w := numerator cs h l2 li j (windingProduct j 2046).2 r
  obtain ⟨chk,hmi⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨chk,hmr⟩ := Bool.and_eq_true_iff.mp chk
  obtain ⟨he,hlog⟩ := Bool.and_eq_true_iff.mp chk
  have HE := reference_error_of_checks hh h2 hI hpos hp r (of_decide_eq_true he) hlog
  have hre : |(referenceNode j).re - (w.1:ℝ) / ((h:ℝ)*bigScale)| ≤ 1/(2:ℝ)^307 := by
    have heq : (atScale (h*bigScale) w).re = (w.1:ℝ) / ((h:ℝ)*bigScale) := by
      rw [atScale,← Complex.ofReal_natCast, div_ofReal_re, val_re, Nat.cast_mul]
    rw [← heq, ← sub_re]; exact (Complex.abs_re_le_norm _).trans HE
  have him : |(referenceNode j).im - (w.2:ℝ) / ((h:ℝ)*bigScale)| ≤ 1/(2:ℝ)^307 := by
    have heq : (atScale (h*bigScale) w).im = (w.2:ℝ) / ((h:ℝ)*bigScale) := by
      rw [atScale,← Complex.ofReal_natCast, div_ofReal_im, val_im, Nat.cast_mul]
    rw [← heq, ← sub_im]; exact (Complex.abs_im_le_norm _).trans HE
  have coord {z : ℝ} {x n : ℤ} (hz : |z - (x:ℝ)/((h:ℝ)*bigScale)| ≤ 1/(2:ℝ)^307)
      (hm : marginTest h x n) : |z-(n:ℝ)/2^272| + 1/(2:ℝ)^307 < (1/2 : ℝ)/2^272 := by
    linarith only [abs_sub_le z ((x:ℝ)/((h:ℝ)*bigScale)) ((n:ℝ)/2^272), hz, marginTest_sound hh hm]
  exact dyadicNode_eq_of_reference_margin j hj _ _ (coord hre hmr) (coord him hmi)

end Fujii.Tangency.BlockGamma.Literal
