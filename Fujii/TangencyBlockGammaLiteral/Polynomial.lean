import Fujii.TangencyBlockGammaLiteral.Shift

/-! Evaluating one integer polynomial on every retained height and on the real interpolation anchors. -/

open Complex Finset Polynomial
namespace Fujii.Tangency.BlockGamma.Literal

def bigScale : ℕ := 2^2944
def lowScale : ℕ := 2^384

def evalInt (w : ZC) : List ℤ → ZC
  | [] => (0,0)
  | a::t => plus (a,0) (times w (evalInt w t))

def abscissa (k : ℕ) : ZC := (32*(k:ℤ)-4096,0)

private noncomputable def affine : ℂ[X] := C 16 * (X-C 2049)
private noncomputable def poly : List ℤ → ℂ[X]
  | [] => 0
  | a::cs => C (a:ℂ) + affine * poly cs

private theorem deg_affine : affine.degree ≤ 1 := by
  rw [affine, degree_C_mul (by norm_num), degree_X_sub_C]

private theorem deg_poly (cs : List ℤ) : (poly cs).degree < cs.length := by
  induction cs with
  | nil => simp [poly]
  | cons a t ih =>
    rw [poly,List.length_cons,Nat.cast_succ]
    apply (degree_add_le ..).trans_lt
    apply max_lt
    · exact degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos t.length)
    · apply (degree_mul_le ..).trans_lt
      calc
        affine.degree + (poly t).degree ≤ 1 + (poly t).degree := add_le_add_left deg_affine _
        _ < (t.length : WithBot ℕ)+1 := by simpa [add_comm] using (WithBot.add_lt_add_left (x := (1 : WithBot ℕ)) (by decide)) ih

private theorem poly_eval (cs : List ℤ) (w : ZC) (z : ℂ) (hw : val w = 16*(z-2049)) :
    (poly cs).eval z = val (evalInt w cs) := by
  induction cs with
  | nil => simp [poly,evalInt,val]
  | cons a t ih =>
    simp only [poly, evalInt, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      affine, Polynomial.eval_sub, Polynomial.eval_X, ih, val_plus, val_times, hw]
    simp [val]

private theorem at_anchor (i : ℕ) : val (abscissa i) = 16*(anchor i-2049) := by
  simp [abscissa,val,anchor]; ring

private theorem at_height (j : ℕ) : val (0,(j:ℤ)) = 16*(vertical 2049 ((j:ℝ)/16) - 2049) := by
  simp [val,vertical]; ring

private theorem anchor_inj : Function.Injective anchor := by
  intro i j h; have hh := congrArg Complex.re h
  simp [anchor] at hh; exact_mod_cast hh

/-- Exact transfer of the polynomial from its real anchors to the complex mesh. -/
theorem evalInt_interpolate (cs : List ℤ) (hcs : cs.length ≤ 256) (j d : ℕ) :
    atScale d (evalInt (0,j) cs) = ∑ i ∈ range 256,
      lagrangeCoeff (range 256) anchor i (vertical 2049 ((j:ℝ)/16)) * atScale d (evalInt (abscissa i) cs) := by
  let z := vertical 2049 ((j:ℝ)/16)
  have hd : (poly cs).degree < ((range 256).card : WithBot ℕ) := (deg_poly cs).trans_le (by simpa using hcs)
  have hp := Lagrange.eq_interpolate (s:=range 256) anchor_inj.injOn hd
  have h := congrArg (Polynomial.eval z) hp
  simp only [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C] at h
  rw [poly_eval cs _ _ (at_height j)] at h
  simp_rw [poly_eval cs _ _ (at_anchor _)] at h
  simp only [atScale,h,Finset.sum_div,lagrangeCoeff]
  apply sum_congr rfl; intro i _; ring

/-- Precision checks for one integer anchor. Its normalized logarithm has the common binary scale. -/
def anchorTest (cs : List ℤ) (h : ℕ) (l2 : ℤ) (i : ℕ) : Bool :=
  let f := (1792+2*i).factorial
  let e := f.log2
  let v := evalInt (abscissa i) cs
  let m := v.1 / h
  decide (0 < h ∧ e ≤ 65536 ∧ v = scale h (m,0)) &&
    logTest bigScale 512 (2^26) (2^e) (f,0) (m-(e:ℤ)*l2,0)

set_option exponentiation.threshold 4096 in
/-- The normalized logarithms used for the high-precision polynomial coefficients. -/
theorem high_log_bound {d : ℕ} {u a : ZC}
    (hc : logTest bigScale 512 (2^26) d u a) :
    ‖log (atScale d u) - atScale bigScale a‖ ≤ 1/(2:ℝ)^2916 := by
  exact (logTest_sound hc).trans (by norm_num [bigScale])

set_option exponentiation.threshold 4096 in
/-- Absolute sample error after restoring the original binary exponent of the factorial. -/
theorem anchorTest_sound {cs : List ℤ} {h : ℕ} {l2 : ℤ} {i : ℕ}
    (h2 : ‖(Real.log 2:ℂ)-atScale bigScale (l2,0)‖ ≤ 1/(2:ℝ)^2916)
    (hc : anchorTest cs h l2 i) :
    ‖(Real.log ((1792+2*i).factorial:ℝ):ℂ) - atScale (h*bigScale) (evalInt (abscissa i) cs)‖ ≤
      1/(2:ℝ)^2899 := by
  let f := (1792+2*i).factorial
  let e := f.log2
  let v := evalInt (abscissa i) cs
  let m := v.1/(h:ℤ)
  obtain ⟨hcheck,hlog⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hh,he,hv⟩ := of_decide_eq_true hcheck
  have H := high_log_bound hlog
  have hf : 0 < f := Nat.factorial_pos _
  have hcplx : val ((f:ℤ),0) = (f:ℂ) := by simp [val]
  have hsplit := log_split ((f:ℤ),0) e (by rw [hcplx]; exact_mod_cast hf.ne')
  rw [hcplx,← Complex.ofReal_natCast,← Complex.ofReal_log (by positivity)] at hsplit
  have hid : atScale (h*bigScale) v = atScale bigScale (m-(e:ℤ)*l2,0) + (e:ℂ)*atScale bigScale (l2,0) := by
    rw [show v = scale h (m,0) from hv]; simp [atScale,val,scale]
    field_simp [show (h:ℂ) ≠ 0 by exact_mod_cast hh.ne']; ring
  change ‖(Real.log (f:ℝ):ℂ) - atScale (h*bigScale) v‖ ≤ _
  rw [hsplit,hid,show ∀ a b c d x : ℂ, a+x*b-(c+x*d)=(a-c)+x*(b-d) by intros; ring]
  apply (norm_add_le _ _).trans; rw [norm_mul,Complex.norm_natCast]
  have he' : (e:ℝ) ≤ 65536 := by exact_mod_cast he
  apply (add_le_add H (mul_le_mul he' h2 (norm_nonneg _) (by norm_num))).trans
  norm_num

set_option exponentiation.threshold 4096 in
/-- Error contributed by all 256 interpolated samples on any retained node. -/
theorem interpolant_error {cs : List ℤ} (hcs : cs.length ≤ 256) {h : ℕ} {l2 : ℤ}
    (h2 : ‖(Real.log 2:ℂ)-atScale bigScale (l2,0)‖ ≤ 1/(2:ℝ)^2916)
    (hall : ∀ i ∈ range 256, anchorTest cs h l2 i) {j : ℕ} (hj : j < 8193) :
    ‖(∑ i ∈ range 256, lagrangeCoeff (range 256) anchor i (vertical 2049 ((j:ℝ)/16)) *
        (Real.log ((1792+2*i).factorial:ℝ):ℂ)) - atScale (h*bigScale) (evalInt (0,j) cs)‖ ≤ 1/(2:ℝ)^341 := by
  have hheight : |(j:ℝ)/16| ≤ 512 := by
    rw [abs_of_nonneg (by positivity)]; have hj' : (j:ℝ) ≤ 8192 := by exact_mod_cast (show j ≤ 8192 by omega)
    linarith
  rw [evalInt_interpolate cs hcs,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ range 256, ((1024:ℝ)^255 * (1/(2:ℝ)^2899)) := by
      apply sum_le_sum; intro i hi
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (norm_lagrangeCoeff_le hi hheight) (anchorTest_sound h2 (hall i hi)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by norm_num

end Fujii.Tangency.BlockGamma.Literal
