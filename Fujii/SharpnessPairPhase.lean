import Fujii.SharpnessPairColumns

/-! Small-angle enclosures and periodicity for the phase of the scaled Euler integral. -/
open Finset Complex
namespace Fujii.SharpnessFine.PairBounds

/-- Rational center used for the log of the Euler cutoff. -/
def logNum : ℤ := 6 * 693147180559945309417232
def logDen : ℤ := 10^24

theorem log64_enclosure : |Real.log 64 - (logNum:ℝ)/logDen| ≤ 6/10^22 := by
  let l : ℝ := 693147180559945309417232/10^24
  have h (x : ℝ) (hx : |x| ≤ 1) := Real.exp_bound (n:=28) hx (by decide)
  have a := h (l-1/10^22) (by norm_num [l])
  have b := h (l+1/10^22) (by norm_num [l])
  rw [abs_sub_le_iff] at a b
  have ha : Real.exp (l-1/10^22) ≤ 2 := by
    have ha := a.1; dsimp [l] at ha ⊢; norm_num [sum_range_succ, Nat.factorial] at ha; linarith only [ha]
  have hb : 2 ≤ Real.exp (l+1/10^22) := by
    have hb := b.2; dsimp [l] at hb ⊢; norm_num [sum_range_succ, Nat.factorial] at hb; linarith only [hb]
  have hlo := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).mpr ha
  have hhi := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mpr hb
  rw [show (64:ℝ) = 2^(6:ℕ) by norm_num, Real.log_pow, abs_sub_le_iff]
  norm_num [logNum, logDen, l] at hlo hhi ⊢; constructor <;> linarith only [hlo,hhi]

theorem phase_period (x : ℝ) (n : ℤ) : phase (x + (n:ℝ)*(2*Real.pi)) = phase x := by
  rw [phase_add]; unfold phase
  have he : I * (((n:ℝ)*(2*Real.pi):ℝ):ℂ) = (n:ℂ)*(2*(Real.pi:ℂ)*I) := by push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I, mul_one]

def angleDen : ℤ := 2^70

def iCoord (im : Bool) (k : ℕ) : ℤ := match k%4 with
  | 0 => if im then 0 else 1
  | 1 => if im then 1 else 0
  | 2 => if im then 0 else -1
  | _ => if im then -1 else 0

private lemma i_coords (k : ℕ) : (I^k).re = (iCoord false k : ℝ) ∧ (I^k).im = (iCoord true k : ℝ) := by
  have he : I^(k%4) = I^k := by
    nth_rw 2 [← Nat.mod_add_div k 4]; rw [pow_add, pow_mul, show I^4=1 by norm_num [pow_succ], one_pow, mul_one]
  rw [← he]; unfold iCoord
  generalize hk : k%4 = r
  have hr : r < 4 := hk ▸ Nat.mod_lt _ (by decide)
  interval_cases r <;> norm_num [pow_succ]

def trigColumn (im : Bool) (t : ℤ) (k : ℕ) : ℤ :=
  (fp * iCoord im k * t^k) / (angleDen^k * k.factorial)
def trigRe (t : ℤ) := isum (trigColumn false t) 48
def trigIm (t : ℤ) := isum (trigColumn true t) 48

/-- The rectangular trigonometric center is certified after integer period reduction. -/
theorem trig_columns_disk (t : ℤ) (ht : |(t:ℝ)/angleDen| ≤ 4) :
    ‖phase ((t:ℝ)/angleDen) - rect (trigRe t) (trigIm t) fp‖ ≤ 1/10^21 := by
  let x : ℝ := (t:ℝ)/angleDen
  let z : ℂ := I * (x:ℂ)
  let p : ℂ := ∑ k ∈ range 48, z^k/k.factorial
  have hn : ‖z‖ ≤ 4 := by simpa only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, x] using ht
  have he := Complex.exp_bound' (n:=48) (x:=z) (by norm_num; linarith)
  have h₁ : ‖phase x - p‖ ≤ (4:ℝ)^48/(48:ℕ).factorial*2 := he.trans <| by gcongr
  let g (b : Bool) (k : ℕ) : ℝ := (iCoord b k:ℝ) * x^k / k.factorial
  have hp : p.re = ∑ k ∈ range 48, g false k := by
    dsimp only [p]; rw [Complex.re_sum]; apply sum_congr rfl; intro k _
    rw [show (k.factorial:ℂ) = ((k.factorial:ℝ):ℂ) by simp, Complex.div_ofReal_re]
    dsimp only [z,g]; rw [mul_pow, ← ofReal_pow, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, (i_coords k).1]
  have hp' : p.im = ∑ k ∈ range 48, g true k := by
    dsimp only [p]; rw [Complex.im_sum]; apply sum_congr rfl; intro k _
    rw [show (k.factorial:ℂ) = ((k.factorial:ℝ):ℂ) by simp, Complex.div_ofReal_im]
    dsimp only [z,g]; rw [mul_pow, ← ofReal_pow, Complex.mul_im, ofReal_re, ofReal_im, mul_zero, zero_add, (i_coords k).2]
  have hs : (0:ℝ) < fp := by norm_num [fp]
  have ha : 0 < angleDen := by decide +kernel
  have hd (b : Bool) : |(∑ k ∈ range 48, g b k) - (isum (trigColumn b t) 48:ℝ)/fp| ≤ (48:ℝ)/fp := by
    apply isum_error hs; intro k
    have hv : 0 < angleDen^k * (k.factorial:ℤ) := by positivity
    have h := ediv_error (fp * iCoord b k * t^k) hv
    have hc : g b k = (((↑(fp*iCoord b k*t^k):ℝ) / (↑(angleDen^k*(k.factorial:ℤ)):ℝ))/fp) := by
      dsimp [g,x]; push_cast; rw [div_pow]; field_simp
    rw [hc, trigColumn, ← sub_div, abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right h hs.le
  have h₂ := Complex.norm_le_abs_re_add_abs_im (p - rect (trigRe t) (trigIm t) fp)
  rw [Complex.sub_re, Complex.sub_im, hp, hp'] at h₂
  apply (norm_sub_le_norm_sub_add_norm_sub _ p _).trans
  exact (add_le_add h₁ (h₂.trans (add_le_add (hd false) (hd true)))).trans (by norm_num [fp,Nat.factorial])

end Fujii.SharpnessFine.PairBounds
