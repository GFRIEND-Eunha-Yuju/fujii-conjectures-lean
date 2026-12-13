import Fujii.SharpnessHardySignsExp
import Fujii.SharpnessBetaEulerEnclosure
import Fujii.VerticalDecay

/-! Certification of logarithms by inversion of the real exponential, and of signed
odd powers on the critical line by a fixed-point complex exponential. -/

open Complex
open Fujii.SharpnessBetaEuler (term term_eq_exp)
namespace Fujii.SharpnessHardySigns

private theorem log_near_one {x r : ℝ} (hx : |x-1| ≤ r) (hr : r ≤ 1/2) :
    |Real.log x| ≤ 2*r := by
  rw [abs_le] at hx ⊢
  have hxpos : 0 < x := by linarith only [hx.1, hr]
  have hr0 : 0 ≤ r := by linarith only [hx.1, hx.2]
  have hl : -(2*r) ≤ 1-x⁻¹ := by
    rw [inv_eq_one_div, le_sub_comm, div_le_iff₀ hxpos]
    nlinarith only [hx.1, mul_nonneg hr0 (show 0 ≤ 2*x-1 by linarith only [hx.1,hr])]
  exact ⟨hl.trans (Real.one_sub_inv_le_log_of_pos hxpos),
    (Real.log_le_sub_one_of_pos hxpos).trans (by linarith only [hx.2,hr0])⟩

/-- A rational candidate for `log b` is certified against `b * exp (-q/S)`. -/
theorem log_of_exp_check {b q S : ℤ} (hb : 0 < b) (hS : 0 < S) {v : Gaussian}
    {E err : ℝ} (hv : ‖Complex.exp (point (-q,0) S) - point v S‖ ≤ E)
    {slack : ℤ} (hm : |b*v.1-S| ≤ slack)
    (hbudget : (b:ℝ)*E + (slack:ℝ)/S ≤ err) (htiny : err ≤ 1/2) :
    |Real.log b - (q:ℝ)/S| ≤ 2*err := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hx : point (-q,0) S = ((-((q:ℝ)/S):ℝ):ℂ) := by
    apply Complex.ext <;> simp [point,neg_div]
  have hr := (Complex.abs_re_le_norm _).trans hv
  rw [hx, ← Complex.ofReal_exp] at hr
  simp only [sub_re, ofReal_re, point] at hr
  have hi : |(b:ℝ)*(v.1:ℝ)/S-1| ≤ (slack:ℝ)/S := by
    rw [show (b:ℝ)*(v.1:ℝ)/S-1=((b:ℝ)*v.1-S)/S by field_simp,
      abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hm) hs.le
  have hprod : |(b:ℝ)*Real.exp (-((q:ℝ)/S))-1| ≤ err := by
    calc _ = |(b:ℝ)*(Real.exp (-((q:ℝ)/S))-(v.1:ℝ)/S) + ((b:ℝ)*v.1/S-1)| := by ring_nf
         _ ≤ _ := abs_add_le ..
         _ ≤ (b:ℝ)*E+(slack:ℝ)/S := by rw [abs_mul, abs_of_pos hb']; gcongr
         _ ≤ err := hbudget
  have h := log_near_one hprod htiny
  rwa [Real.log_mul hb'.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at h

/-- Integer arguments encode `-(1/2 + it)*q/S` exactly at `t=p/d`. -/
def powerArg (q p d : ℤ) : Gaussian := (-d*q,-2*p*q)

theorem point_powerArg (q p : ℤ) {d S : ℤ} (hd : 0 < d) (hS : 0 < S) :
    point (powerArg q p d) (2*d*S) = -vertical (1/2) ((p:ℝ)/d) * (((q:ℝ)/S : ℝ) : ℂ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  apply Complex.ext <;> simp [point,powerArg,vertical] <;> field_simp <;> ring

/-- A perturbation of the logarithm of the base gives a uniform complex disk. -/
private theorem exp_argument_error {s : ℂ} {x u e : ℝ} (hs : 0 ≤ s.re) (hu : 0 ≤ u)
    (he : |x-u| ≤ e) (ht : ‖s‖*e ≤ 1) :
    ‖Complex.exp (-s*(x:ℂ)) - Complex.exp (-s*(u:ℂ))‖ ≤ 2*(‖s‖*e) := by
  let z := -s*(u:ℂ)
  let δ := -s*((x-u:ℝ):ℂ)
  have hz : ‖Complex.exp z‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff]; simp only [z, Complex.mul_re,
      neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hu
  have hδ : ‖δ‖ ≤ ‖s‖*e := by
    rw [show ‖δ‖ = ‖s‖*|x-u| by dsimp only [δ]; rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  rw [show -s*(x:ℂ)=z+δ by dsimp [z,δ]; push_cast; ring, Complex.exp_add,
      show Complex.exp (-s*(u:ℂ))=Complex.exp z from rfl, ← mul_sub_one, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans
    ((Complex.norm_exp_sub_one_le (hδ.trans ht)).trans (by gcongr))

/-- Signed dyadic approximations, including the parity in the analytic Euler sum. -/
def signed (n : ℕ) (v : Gaussian) : Gaussian := ((-1:ℤ)^n*v.1, (-1:ℤ)^n*v.2)

private theorem point_signed (n : ℕ) (v : Gaussian) (S : ℤ) :
    point (signed n v) S = (-1:ℂ)^n * point v S := by
  rw [show (-1:ℂ)^n = (((-1:ℤ)^n:ℤ):ℂ) by push_cast; rfl,
    ← Complex.ofReal_intCast]
  apply Complex.ext <;> simp only [point,signed,Complex.re_ofReal_mul,Complex.im_ofReal_mul, Int.cast_mul,mul_div_assoc]

/-- Transfer simultaneous logarithm and exponential error bounds to the true Euler term. -/
theorem term_error (n : ℕ) {q p d S : ℤ} (hd : 0 < d) (hS : 0 < S) (hq : 0 ≤ q)
    {s : ℂ} (hs : s = vertical (1/2) ((p:ℝ)/d)) {e E : ℝ}
    (hlog : |Real.log (1+2*(n:ℝ)) - (q:ℝ)/S| ≤ e) (ht : ‖s‖*e ≤ 1)
    (v : Gaussian) (hv : ‖Complex.exp (point (powerArg q p d) (2*d*S)) - point v S‖ ≤ E) :
    ‖term s n - point (signed n v) S‖ ≤ 2*(‖s‖*e)+E := by
  have hu : 0 ≤ (q:ℝ)/S := div_nonneg (by exact_mod_cast hq) (by exact_mod_cast hS.le)
  rw [point_powerArg q p hd hS, ← hs] at hv
  rw [term_eq_exp,point_signed,← mul_sub,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (exp_argument_error (by rw [hs]; norm_num) hu hlog ht) hv)

end Fujii.SharpnessHardySigns
