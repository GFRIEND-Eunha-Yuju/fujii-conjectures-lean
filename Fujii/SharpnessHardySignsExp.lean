import Fujii.SharpnessPairRound
import Mathlib.Analysis.Complex.Exponential

/-! A fixed-point complex exponential on the closed left half-plane. The executable
operations are integer multiplication, division and addition. The Taylor argument is
reduced by a power of two, and the reduced exponential is squared with rounding. -/

open Finset Complex
open Fujii.SharpnessFine.PairBounds (ediv_error)
namespace Fujii.SharpnessHardySigns

abbrev Gaussian := ℤ × ℤ
noncomputable def point (a : Gaussian) (d : ℤ) : ℂ := ⟨(a.1:ℝ)/d, (a.2:ℝ)/d⟩

def plus (a b : Gaussian) : Gaussian := (a.1+b.1, a.2+b.2)

def mulDiv (a b : Gaussian) (d : ℤ) : Gaussian :=
  ((a.1*b.1-a.2*b.2)/d, (a.1*b.2+a.2*b.1)/d)

private theorem point_plus (a b : Gaussian) (S : ℤ) : point (plus a b) S = point a S + point b S := by
  apply Complex.ext <;> simp [point, plus, add_div]

/-- Two scalar roundings enclose a complex product in a disk of radius `2/S`. -/
theorem mulDiv_error (a b : Gaussian) {d S : ℤ} (hd : 0 < d) (hS : 0 < S) :
    ‖point a d * point b S - point (mulDiv a b d) S‖ ≤ 2/(S:ℝ) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hr := ediv_error (a.1*b.1-a.2*b.2) hd
  have hi := ediv_error (a.1*b.2+a.2*b.1) hd
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [point, mulDiv, sub_re, sub_im, mul_re, mul_im]
  push_cast at hr hi
  rw [show (a.1:ℝ)/d*((b.1:ℝ)/S) - (a.2:ℝ)/d*((b.2:ℝ)/S) =
        ((a.1:ℝ)*b.1-(a.2:ℝ)*b.2)/d/S by ring,
      show (a.1:ℝ)/d*((b.2:ℝ)/S) + (a.2:ℝ)/d*((b.1:ℝ)/S) =
        ((a.1:ℝ)*b.2+(a.2:ℝ)*b.1)/d/S by ring,
      ← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos hs, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hr,hi]) hs.le

private theorem point_mul_den (a : Gaussian) (d : ℤ) (k : ℕ) :
    point a (d*k) = point a d / (k:ℂ) := by
  apply Complex.ext <;> simp [point, ← div_div, ← Complex.ofReal_natCast, div_ofReal_re, div_ofReal_im]

/-- The current Taylor term and the sum of the preceding terms. -/
def series (a : Gaussian) (d S : ℤ) : ℕ → Gaussian × Gaussian
  | 0 => ((S,0),(0,0))
  | j+1 => let vs := series a d S j
           (mulDiv a vs.1 (d*(j+1:ℕ)), plus vs.2 vs.1)

private theorem series_error (a : Gaussian) {d S : ℤ} (hd : 0 < d) (hS : 0 < S)
    (hsmall : ‖point a d‖ ≤ 1/2) (n : ℕ) :
    ‖point a d ^ n / n.factorial - point (series a d S n).1 S‖ ≤ 4/(S:ℝ) ∧
    ‖(∑ j ∈ range n, point a d ^ j / j.factorial) - point (series a d S n).2 S‖ ≤ n*(4/(S:ℝ)) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  induction n with
  | zero =>
    have hv : point (S,0) S = 1 := by apply Complex.ext <;> simp [point, hs.ne']
    have hz : point (0,0) S = 0 := by apply Complex.ext <;> simp [point]
    simp [series, hv, hz]
    positivity
  | succ n ih =>
    let u := point a d
    let p := u^n / n.factorial
    let v := (series a d S n).1
    let c := u / (n+1:ℕ)
    have hc : ‖c‖ ≤ 1/2 := by
      dsimp only [c]; rw [norm_div, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos n)).trans hsmall
    have hmul := mulDiv_error a v (d := d*(n+1:ℕ)) (S := S) (mul_pos hd (by positivity)) hS
    rw [point_mul_den] at hmul
    have he : u^(n+1) / (n+1).factorial = c*p := by
      simp only [c,p,pow_succ,Nat.factorial_succ,Nat.cast_mul]; ring
    constructor
    · change ‖u^(n+1)/(n+1).factorial - point (mulDiv a v (d*(n+1:ℕ))) S‖ ≤ _
      rw [he]; apply (norm_sub_le_norm_sub_add_norm_sub _ (c*point v S) _).trans
      rw [← mul_sub, norm_mul]
      exact ((add_le_add (mul_le_mul hc ih.1 (norm_nonneg _) (by norm_num)) hmul)).trans_eq (by ring)
    · rw [sum_range_succ]; change ‖(_ + p) - point (plus _ v) S‖ ≤ _
      rw [point_plus, add_sub_add_comm]
      exact (norm_add_le _ _).trans ((add_le_add ih.2 ih.1).trans_eq (by push_cast; ring))

/-- Taylor approximation before repeated squaring. -/
def reducedExp (a : Gaussian) (d S : ℤ) (n : ℕ) := (series a d S n).2

private theorem reduced_error (a : Gaussian) {d S : ℤ} (hd : 0 < d) (hS : 0 < S)
    {r : ℝ} (hu : ‖point a d‖ ≤ r) (hr : r ≤ 1/2) (n : ℕ) :
    ‖Complex.exp (point a d) - point (reducedExp a d S n) S‖ ≤ 2*r^n + n*(4/(S:ℝ)) := by
  have hx := hu.trans hr
  have hn : 1 ≤ (n+1:ℕ) := Nat.succ_pos n
  have h := Complex.exp_bound' (x := point a d) (n := n)
    ((div_le_self (norm_nonneg _) (by exact_mod_cast hn)).trans hx)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range n, point a d ^ j / j.factorial) _).trans
  apply add_le_add _ (series_error a hd hS hx n).2
  have hf : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact h.trans ((mul_le_mul_of_nonneg_right ((div_le_self (by positivity) hf).trans
    (pow_le_pow_left₀ (norm_nonneg _) hu n)) (by norm_num)).trans_eq (mul_comm _ _))

def squares (S : ℤ) (v : Gaussian) : ℕ → Gaussian
  | 0 => v
  | k+1 => let w := squares S v k; mulDiv w w S

private theorem squares_error {f : ℂ} (hf : ‖f‖ ≤ 1) {v : Gaussian} {S : ℤ} (hS : 0 < S)
    {e : ℝ} (he : ‖f-point v S‖ ≤ e) (k : ℕ) (ht : 3^k*(e+2/(S:ℝ)) ≤ 1) :
    ‖f^(2^k:ℕ) - point (squares S v k) S‖ ≤ 3^k*(e+2/(S:ℝ))-2/(S:ℝ) := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have he0 := (norm_nonneg _).trans he
  induction k with
  | zero => simpa [squares] using he
  | succ k ih =>
    have hstep : 3^k*(e+2/(S:ℝ)) ≤ 3^(k+1)*(e+2/(S:ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity)
    have hb := ih (hstep.trans ht)
    let u := f^(2^k:ℕ)
    let w := squares S v k
    let a := point w S
    have h₁ : ‖u‖ ≤ 1 := by dsimp [u]; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hf
    have h₂ : ‖a‖ ≤ 2 := by
      have h := norm_le_insert' a u
      rw [norm_sub_rev a u] at h
      have hh := hstep.trans ht
      change ‖u-a‖ ≤ _ at hb
      linarith only [h,h₁,hh,hb,show (0:ℝ) ≤ 2/S by positivity]
    have hx : ‖u*u-a*a‖ ≤ ‖u-a‖*3 := by
      rw [show u*u-a*a=(u-a)*(u+a) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith only [h₁,h₂])) (norm_nonneg _)
    rw [pow_succ (2:ℕ) k, pow_mul, pow_two]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (a*a) _).trans
    have hround := mulDiv_error w w hS hS
    exact ((add_le_add (hx.trans (mul_le_mul_of_nonneg_right hb (by norm_num))) hround)).trans
      (by rw [pow_succ]; linarith only [show (0:ℝ) ≤ 2/S by positivity])

/-- Executable complex exponential. -/
def integerExp (a : Gaussian) (d S : ℤ) (k n : ℕ) : Gaussian :=
  squares S (reducedExp a (d * (2^k:ℕ)) S n) k

/-- Error including truncation and every fixed-point division. -/
theorem integerExp_error (a : Gaussian) {d S : ℤ} (hd : 0 < d) (hS : 0 < S) (k n : ℕ)
    {T : ℝ} (hn : ‖point a d‖ ≤ T) (ha : (point a d).re ≤ 0)
    (hr : T/2^k ≤ 1/2) {E : ℝ}
    (hE : 3^k * (2 * (T/2^k)^n + n*(4/(S:ℝ)) + 2/(S:ℝ)) ≤ E) (h1 : E ≤ 1) :
    ‖Complex.exp (point a d) - point (integerExp a d S k n) S‖ ≤ E := by
  let d' := d * (2^k:ℕ)
  have hd' : 0 < d' := mul_pos hd (by positivity)
  have hw : point a d' = point a d / (2^k:ℕ) := point_mul_den _ _ _
  have hu : ‖point a d'‖ ≤ T/2^k := by
    rw [hw,norm_div,Complex.norm_natCast,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right hn (by positivity)
  have hf : ‖Complex.exp (point a d')‖ ≤ 1 := by
    rw [Complex.norm_exp,Real.exp_le_one_iff,hw, ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg ha (by positivity)
  have h := squares_error hf hS (reduced_error a hd' hS hu hr n) k (hE.trans h1)
  have hpow : Complex.exp (point a d') ^ (2^k:ℕ) = Complex.exp (point a d) := by
    rw [← Complex.exp_nat_mul,hw]
    congr 1
    field_simp
  rw [hpow] at h
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  exact h.trans ((sub_le_self _ (div_nonneg (by norm_num) hS'.le)).trans hE)

end Fujii.SharpnessHardySigns
