import Fujii.TangencyBlockGammaRational
import Mathlib.Analysis.Real.Pi.Bounds

/-! Integer arithmetic certifying principal logarithms of Gaussian rational numbers. -/

open Complex Finset
namespace Fujii.Tangency.BlockGamma.Literal

abbrev ZC := ℤ × ℤ

def plus (u v : ZC) : ZC := (u.1 + v.1, u.2 + v.2)
def minus (u v : ZC) : ZC := (u.1 - v.1, u.2 - v.2)
def times (u v : ZC) : ZC := (u.1*v.1 - u.2*v.2, u.1*v.2 + u.2*v.1)
def scale (d : ℤ) (u : ZC) : ZC := (d*u.1,d*u.2)
def quot (u : ZC) (d : ℕ) : ZC := (u.1 / d,u.2 / d)
def size (u : ZC) : ℕ := u.1.natAbs + u.2.natAbs
noncomputable def val (u : ZC) : ℂ := (u.1:ℂ) + (u.2:ℂ)*I
noncomputable def atScale (b : ℕ) (u : ZC) : ℂ := val u / b

@[simp] theorem val_plus (u v : ZC) : val (plus u v) = val u + val v := by simp [plus,val]; ring
@[simp] theorem val_minus (u v : ZC) : val (minus u v) = val u - val v := by simp [minus,val]; ring
@[simp] theorem val_times (u v : ZC) : val (times u v) = val u * val v := by
  simp [val,times]; linear_combination (-(u.2:ℂ)*(v.2:ℂ)) * Complex.I_mul_I
@[simp] theorem val_scale (d : ℤ) (u : ZC) : val (scale d u) = (d:ℂ)*val u := by simp [scale,val]; ring
@[simp] theorem val_re (u : ZC) : (val u).re = u.1 := by simp [val]
@[simp] theorem val_im (u : ZC) : (val u).im = u.2 := by simp [val]
theorem norm_val_le (u : ZC) : ‖val u‖ ≤ size u := by
  simpa [size,Nat.cast_natAbs] using norm_le_abs_re_add_abs_im (val u)

private theorem cast_ediv_err (a : ℤ) {b : ℕ} (hb : 0 < b) :
    |(a:ℝ) / b - (a / (b:ℤ) : ℤ)| ≤ 1 := by
  have hn : 0 < (b:ℤ) := by exact_mod_cast hb
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have h : a % (b:ℤ) + (b:ℤ)*(a/(b:ℤ)) = a := Int.emod_add_mul_ediv ..
  have h' : ((a % (b:ℤ) : ℤ) : ℝ) + (b:ℝ)*(a/(b:ℤ) : ℤ) = (a:ℝ) := by exact_mod_cast h
  have hlo : 0 ≤ ((a % (b:ℤ) : ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg a hn.ne'
  have hhi : ((a % (b:ℤ) : ℤ):ℝ) ≤ (b:ℝ) := by exact_mod_cast (Int.emod_lt_of_pos a hn).le
  rw [div_sub' hb'.ne', abs_div, abs_of_pos hb', div_le_iff₀ hb', one_mul]
  rw [show (a:ℝ) - b*(a/(b:ℤ) : ℤ) = ((a % (b:ℤ) : ℤ):ℝ) by linarith, abs_of_nonneg hlo]
  exact hhi

private theorem quot_err (u : ZC) {b : ℕ} (hb : 0 < b) : ‖val u/b - val (quot u b)‖ ≤ 2 := by
  have hr : (val u / (b:ℂ)).re = (u.1:ℝ)/b := by rw [← Complex.ofReal_natCast,div_ofReal_re,val_re]
  have hi : (val u / (b:ℂ)).im = (u.2:ℝ)/b := by rw [← Complex.ofReal_natCast,div_ofReal_im,val_im]
  apply (norm_le_abs_re_add_abs_im _).trans
  simp only [sub_re,sub_im,hr,hi,val_re,val_im,quot]
  linarith [cast_ediv_err u.1 hb,cast_ediv_err u.2 hb]

/-- Current Taylor term and sum of all earlier terms, both scaled by `b`. -/
def expSteps (b : ℕ) (a : ZC) : ℕ → ZC × ZC
  | 0 => ((b,0),(0,0))
  | n+1 => let (term, acc) := expSteps b a n
           (quot (times a term) (b*(n+1)), plus acc term)

private theorem term_and_sum_error {b : ℕ} (hb : 0 < b) (a : ZC) (ha : size a ≤ 3*b) (n : ℕ) :
    let x := atScale b a
    ‖x^n/n.factorial - atScale b (expSteps b a n).1‖ ≤ (6*n:ℝ)/b ∧
    ‖(∑ k ∈ range n, x^k/k.factorial) - atScale b (expSteps b a n).2‖ ≤ (6*(n:ℝ)^2)/b := by
  let x := atScale b a
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hbc : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hx : ‖x‖ ≤ 3 := by
    rw [show x = val a / b from rfl,norm_div,Complex.norm_natCast,div_le_iff₀ hb']
    exact (norm_val_le a).trans (by exact_mod_cast ha)
  induction n with
  | zero => simp [expSteps,atScale,val,hbc]
  | succ n ih =>
    dsimp only at ih ⊢
    let u := (expSteps b a n).1
    let v := (expSteps b a n).2
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hstep : ‖x*atScale b u/(n+1:ℂ) - atScale b (quot (times a u) (b*(n+1)))‖ ≤ 2/(b:ℝ) := by
      have h := quot_err (times a u) (Nat.mul_pos hb (Nat.succ_pos n))
      rw [val_times,Nat.cast_mul,Nat.cast_succ] at h
      have he : x*atScale b u/(n+1:ℂ) - atScale b (quot (times a u) (b*(n+1))) =
          ((val a*val u)/((b:ℂ)*(n+1)) - val (quot (times a u) (b*(n+1))))/b := by
        dsimp [x,atScale]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
      rw [he,norm_div,Complex.norm_natCast]; exact div_le_div_of_nonneg_right h hb'.le
    have hterm : x^(n+1)/(n+1).factorial - x*atScale b u/(n+1:ℂ) =
        x*(x^n/n.factorial-atScale b u)/(n+1:ℂ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    have hnorm : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by norm_cast
    constructor
    · change ‖x^(n+1)/(n+1).factorial - atScale b (quot (times a u) (b*(n+1)))‖ ≤ _
      apply (norm_sub_le_norm_sub_add_norm_sub _ (x*atScale b u/(n+1:ℂ)) _).trans
      rw [hterm,norm_div,norm_mul,hnorm,Nat.cast_succ]
      calc
        _ ≤ 3*(6*n/b)/((n:ℝ)+1)+2/b := by gcongr; exact ih.1
        _ ≤ 6*((n:ℝ)+1)/b := by
          field_simp [hb',hn]; nlinarith [sq_nonneg (3*(n:ℝ)-2)]
    · change ‖(∑ k ∈ range (n+1), x^k/k.factorial) - atScale b (plus v u)‖ ≤ _
      rw [sum_range_succ,show atScale b (plus v u) = atScale b v + atScale b u by simp [atScale,add_div]]
      rw [show ∀ a b c d : ℂ, a+b-(c+d) = (a-c)+(b-d) by intros; ring]
      apply (norm_add_le _ _).trans ((add_le_add ih.2 ih.1).trans _)
      rw [← add_div,Nat.cast_succ]; gcongr; nlinarith [Nat.cast_nonneg (α:=ℝ) n]

/-- Integer conditions for a candidate principal log of `u/d` with scale `b`.
The `slack` is measured in units of `1/b` after exponentiating. -/
def logTest (b n slack d : ℕ) (u a : ZC) : Bool :=
  decide (0 < b ∧ 0 < d ∧ 5 ≤ n ∧ size a ≤ 3*b ∧ 0 ≤ a.1 ∧ a.2.natAbs ≤ 2*b ∧
    2*3^n*b ≤ n.factorial ∧ 2*(6*n^2+1+slack) ≤ b ∧
    size (minus (scale b u) (scale d (expSteps b a n).2)) ≤ slack*d)

private theorem small_log {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖log (1+z)‖ ≤ 2*‖z‖ := by
  have h := Complex.norm_log_sub_logTaylor_le 0 (lt_of_le_of_lt hz (by norm_num))
  simp [Complex.logTaylor] at h
  apply h.trans
  rw [mul_comm]; gcongr
  exact inv_le_of_inv_le₀ (by linarith) (by norm_num; linarith)

theorem logTest_sound {b n slack d : ℕ} {u a : ZC} (hc : logTest b n slack d u a) :
    ‖Complex.log (atScale d u) - atScale b a‖ ≤ 2*((6*n^2+1+slack:ℕ):ℝ)/b := by
  obtain ⟨hb,hd,hn,ha,har,hai,hfac,hbudget,htest⟩ := of_decide_eq_true hc
  let x := atScale b a
  let y := atScale d u
  let p := (expSteps b a n).2
  let err : ℝ := ((6*n^2+1+slack:ℕ):ℝ)/b
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : err ≤ 1/2 := by
    rw [show err = _ from rfl,div_le_iff₀ hb']; have h : 2*((6*n^2+1+slack:ℕ):ℝ) ≤ (b:ℝ) := by exact_mod_cast hbudget
    linarith
  have hx : ‖x‖ ≤ 3 := by
    rw [show x = val a/b from rfl,norm_div,Complex.norm_natCast,div_le_iff₀ hb']
    exact (norm_val_le a).trans (by exact_mod_cast ha)
  have htail := Complex.exp_bound' (x:=x) (n:=n) (by
    rw [div_le_iff₀ (by positivity)]; have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
    push_cast; linarith)
  have hf' : 2*(3:ℝ)^n*b ≤ n.factorial := by exact_mod_cast hfac
  have hf : 0 < (n.factorial:ℝ) := by positivity
  have ht : ‖x‖^n / n.factorial * 2 ≤ 1/(b:ℝ) := by
    grw [hx]; rw [le_div_iff₀ hb']; field_simp [hf]; linarith
  have hz : ‖y - atScale b p‖ ≤ (slack:ℝ)/b := by
    have hdiff : y - atScale b p = val (minus (scale b u) (scale d p)) / ((d:ℂ)*b) := by
      simp [y,atScale]; field_simp [show (b:ℂ) ≠ 0 by exact_mod_cast hb.ne',show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne']
    rw [hdiff,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,div_le_div_iff₀ (mul_pos hd' hb') hb']
    have h : ‖val (minus (scale b u) (scale d p))‖ ≤ (slack:ℝ)*d :=
      (norm_val_le _).trans (by exact_mod_cast htest)
    nlinarith [mul_le_mul_of_nonneg_right h hb'.le]
  have hxy : ‖y-exp x‖ ≤ err := by
    rw [norm_sub_rev]; apply (norm_sub_le_norm_sub_add_norm_sub _ (atScale b p) _).trans
    rw [norm_sub_rev (atScale b p) y]
    have hp := (norm_sub_le_norm_sub_add_norm_sub (exp x) (∑ k ∈ range n,x^k/k.factorial) (atScale b p)).trans
      (add_le_add (htail.trans ht) (term_and_sum_error hb a ha n).2)
    calc
      _ ≤ (1/(b:ℝ)+6*(n:ℝ)^2/b)+slack/b := add_le_add hp hz
      _ = err := by simp [err]; ring
  have hre : 0 ≤ x.re := by change 0 ≤ (val a/(b:ℂ)).re; rw [← Complex.ofReal_natCast,div_ofReal_re,val_re]; positivity
  have hxi : |x.im| ≤ 2 := by
    change |(val a/(b:ℂ)).im| ≤ 2
    rw [← Complex.ofReal_natCast,div_ofReal_im,val_im,abs_div,abs_of_pos hb',div_le_iff₀ hb']
    simpa only [Nat.cast_natAbs,Int.cast_abs,Nat.cast_mul,Nat.cast_ofNat] using
      (show (a.2.natAbs:ℝ) ≤ ((2*b:ℕ):ℝ) by exact_mod_cast hai)
  have hxe : 1 ≤ ‖exp x‖ := by simpa [Complex.norm_exp] using Real.one_le_exp hre
  let z := (y-exp x)/exp x
  have hzn : ‖z‖ ≤ err := by rw [show z = _ from rfl,norm_div]; exact (div_le_self (norm_nonneg _) hxe).trans hxy
  have hzlog := small_log (hzn.trans he)
  have him := (Complex.abs_im_le_norm (log (1+z))).trans (hzlog.trans (mul_le_mul_of_nonneg_left (hzn.trans he) (by norm_num)))
  have harg := abs_le.mp hxi
  have harg' := abs_le.mp him
  have hpi := Real.pi_gt_three
  have harg₁ : -Real.pi < (x+log (1+z)).im := by rw [add_im]; linarith [harg.1,harg'.1]
  have harg₂ : (x+log (1+z)).im ≤ Real.pi := by rw [add_im]; linarith [harg.2,harg'.2]
  have hne : (1+z) ≠ 0 := by
    intro h
    have hv : z = -1 := by linear_combination h
    rw [hv,norm_neg,norm_one] at hzn; linarith
  have hval : exp (x+log (1+z)) = y := by rw [exp_add,exp_log hne]; dsimp [z]; field_simp; ring
  change ‖log y-x‖ ≤ _
  rw [← hval,Complex.log_exp harg₁ harg₂,add_sub_cancel_left]; exact hzlog.trans ((mul_le_mul_of_nonneg_left hzn (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp [err]; ring))

end Fujii.Tangency.BlockGamma.Literal
