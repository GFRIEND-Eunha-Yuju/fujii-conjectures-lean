import Fujii.SharpnessPairGamma
import Fujii.SharpnessPairRound
import Fujii.SharpnessPairVariation

/-! Fixed-point evaluation of the scaled Gamma rational function. -/
open Complex Finset
namespace Fujii.SharpnessFine.PairBounds
set_option maxRecDepth 8192

/-- Components are rounded at a finer scale than the uniform analytic error. -/
def fp : ℤ := 10^26

noncomputable def rect (r u w : ℤ) : ℂ := ⟨(r:ℝ)/w, (u:ℝ)/w⟩

def gammaColumn (imaginary : Bool) (r u w : ℤ) (k : ℕ) : ℤ :=
  let d := r + (k:ℤ)*w
  let c := if imaginary then -u else d
  (fp * (-64)^k * w * c) / ((k.factorial:ℤ) * (d^2 + u^2))

def gammaRe (r u w : ℤ) := isum (gammaColumn false r u w) 257
def gammaIm (r u w : ℤ) := isum (gammaColumn true r u w) 257

private theorem term_eq_rect {r u w : ℤ} (hr : 0 < r) (hw : 0 < w) (k : ℕ) :
    (-64:ℂ)^k / k.factorial / (rect r u w + k) =
    rect ((-64)^k*w*(r+(k:ℤ)*w)) ((-64)^k*w*(-u))
      ((k.factorial:ℤ)*((r+(k:ℤ)*w)^2+u^2)) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hd : 0 < (r:ℝ)+(k:ℝ)*w := by positivity
  have hs : 0 < ((r:ℝ)+k*w)^2+(u:ℝ)^2 := by positivity
  have hfac : 0 < (k.factorial:ℝ) := by positivity
  apply (div_eq_iff (Complex.ne_zero_of_re_pos (by change 0 < (r:ℝ)/w+k; positivity))).mpr
  have he : (-64:ℂ)^k / k.factorial = (((-64:ℝ)^k / k.factorial : ℝ):ℂ) := by push_cast; rfl
  rw [he]; apply Complex.ext <;>
    simp only [rect, add_re, add_im, natCast_re, natCast_im, add_zero, mul_re, mul_im, ofReal_re, ofReal_im] <;>
    push_cast <;> field_simp [hw'.ne', hs.ne', hfac.ne'] <;> ring

/-- Enclosure of the Gamma function at the actual rational evaluation point. -/
theorem gamma_columns_disk {r u w : ℤ} (hr : 0 < r) (hw : 0 < w) (hrw : r ≤ w) :
    ‖scaledGamma (rect r u w) - rect (gammaRe r u w) (gammaIm r u w) fp‖ ≤ 2/10^21 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hfp : (0:ℝ) < fp := by norm_num [fp]
  have h₁ := scaledGamma_sub_poly_le (z:=rect r u w) (div_pos hr' hw')
    ((div_le_one hw').mpr (by exact_mod_cast hrw))
  let col (b : Bool) (k : ℕ) : ℤ := (-64)^k*w*(if b then -u else r+(k:ℤ)*w)
  let den (k : ℕ) : ℤ := (k.factorial:ℤ)*((r+(k:ℤ)*w)^2+u^2)
  let g (b : Bool) (k : ℕ) : ℝ := (col b k:ℝ)/(den k:ℝ)
  have hcol (b : Bool) : |(∑ i ∈ range 257, g b i) - (isum (gammaColumn b r u w) 257:ℝ)/fp| ≤ (257:ℝ)/fp := by
    apply isum_error hfp
    intro k
    have hden : 0 < den k := by dsimp [den]; positivity
    have h := ediv_error (fp * col b k) hden
    have h' : gammaColumn b r u w k = fp * col b k / den k := by simp [gammaColumn,col,den,mul_assoc]
    rw [h']; dsimp only [g]
    rw [show (col b k:ℝ)/(den k:ℝ) = ((↑(fp*col b k):ℝ)/(den k:ℝ))/fp by
      push_cast; field_simp]; rw [← sub_div, abs_div, abs_of_pos hfp]
    exact div_le_div_of_nonneg_right h hfp.le
  have hre : (gammaPolynomial (rect r u w)).re = ∑ i ∈ range 257, g false i := by
    unfold gammaPolynomial; rw [Complex.re_sum]; apply sum_congr rfl; intro k _
    rw [term_eq_rect hr hw]; rfl
  have him : (gammaPolynomial (rect r u w)).im = ∑ i ∈ range 257, g true i := by
    unfold gammaPolynomial; rw [Complex.im_sum]; apply sum_congr rfl; intro k _
    rw [term_eq_rect hr hw]; rfl
  have h₂ := Complex.norm_le_abs_re_add_abs_im (gammaPolynomial (rect r u w) - rect (gammaRe r u w) (gammaIm r u w) fp)
  rw [Complex.sub_re, Complex.sub_im, hre, him] at h₂
  dsimp only [rect, gammaRe, gammaIm] at h₂
  apply (norm_sub_le_norm_sub_add_norm_sub _ (gammaPolynomial (rect r u w)) _).trans
  apply (add_le_add h₁ (h₂.trans (add_le_add (hcol false) (hcol true)))).trans
  norm_num [fp]

end Fujii.SharpnessFine.PairBounds
