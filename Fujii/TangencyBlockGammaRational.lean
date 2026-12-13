import Fujii.TangencyBlockGamma
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Rational Taylor centers for the retained values of the normalized log Gamma. -/

open Finset Complex
open scoped BigOperators Real
namespace Fujii.Tangency.BlockGamma

/-- A Gaussian rational, represented by its two rational coordinates. -/
abbrev QR := QuadraticAlgebra ℚ (-1) 0

private def realRat (x : ℚ) : QR := algebraMap ℚ QR x

/-- The complex interpretation of a pair of rational coordinates. -/
noncomputable def interpret : QR →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨I, by simp⟩

private theorem interpret_realRat (x : ℚ) : interpret (realRat x) = (x : ℂ) :=
  interpret.commutes x

theorem interpret_mk (x y : ℚ) : interpret ⟨x,y⟩ = (x:ℂ) + (y:ℂ)*I := by
  simp [interpret, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

/-- Polynomial of degree `p` for the principal logarithm near 1. -/
def taylor (p : ℕ) (z : QR) : QR :=
  ∑ k ∈ range (p+1), realRat ((-1:ℚ)^(k+1) / k) * z^k

private theorem interpret_taylor (p : ℕ) (z : QR) :
    interpret (taylor p z) = Complex.logTaylor (p+1) (interpret z) := by
  simp only [taylor, map_sum, map_mul, map_pow, interpret_realRat, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.logTaylor]
  apply sum_congr rfl; intro k _; ring

private theorem taylor_error {z : QR} {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hz : ‖interpret z‖ ≤ c) (p : ℕ) :
    ‖Complex.log (1+interpret z) - interpret (taylor p z)‖ ≤ c^(p+1) / (1-c) := by
  rw [interpret_taylor]
  apply (Complex.norm_log_sub_logTaylor_le p (hz.trans_lt hc')).trans
  have hi : (1 - ‖interpret z‖)⁻¹ ≤ (1-c)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  calc
    _ ≤ ‖interpret z‖^(p+1) * (1-‖interpret z‖)⁻¹ := by
      apply div_le_self
      · exact mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))
      · linarith [Nat.cast_nonneg (α:=ℝ) p]
    _ ≤ c^(p+1) * (1-c)⁻¹ := by
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) hi (inv_nonneg.mpr (by linarith)) (pow_nonneg hc _)
    _ = _ := (div_eq_mul_inv _ _).symm

private theorem taylor_half {z : QR} (hz : ‖interpret z‖ ≤ 1/2) (p : ℕ) :
    ‖Complex.log (1+interpret z) - interpret (taylor p z)‖ ≤ (1/2:ℝ)^p := by
  apply (taylor_error (by norm_num) (by norm_num) hz p).trans_eq
  rw [pow_succ]; ring

/-- Approximation to `log n`, using the scale `2^(log2 n+1)`. Extra Taylor terms pay
for multiplying the approximation to `log 2` by the number of scale bits. -/
def natLog (p n : ℕ) : QR :=
  let e := n.log2 + 1
  let degree := p + (e+1).log2 + 1
  taylor degree (realRat ((n:ℚ) / 2^e - 1)) - realRat e * taylor degree (realRat (-(1/2)))

/-- Accuracy in absolute complex norm, uniform over positive integers of any bit length. -/
theorem natLog_error (p n : ℕ) (hn : n ≠ 0) :
    ‖(Real.log (n:ℝ) : ℂ) - interpret (natLog p n)‖ ≤ (1/2:ℝ)^p := by
  let e := n.log2 + 1
  let pad := (e+1).log2 + 1
  let d := p + pad
  let x := (n:ℝ) / 2^e
  have hp : 0 < x := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (by positivity)
  have hlow : 1/2 ≤ x := by
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^e)).mpr
    have h : (2:ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn
    dsimp only [e]; rw [pow_succ]; linarith
  have hhigh : x ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^e)).mpr
    simp only [one_mul]; exact_mod_cast (Nat.lt_log2_self (n:=n)).le
  let a := realRat ((n:ℚ) / 2^e - 1)
  let b := realRat (-(1/2))
  have ha : interpret a = ((x-1:ℝ):ℂ) := by simp [a, x, interpret_realRat]
  have hb : interpret b = (-1/2 : ℂ) := by norm_num [b, interpret_realRat]
  have h1 := taylor_half (z:=a) (by rw [ha, Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩) d
  have h2 := taylor_half (z:=b) (by rw [hb]; norm_num) d
  have hlog : (Real.log (n:ℝ):ℂ) = Complex.log (1+interpret a) - (e:ℂ)*Complex.log (1+interpret b) := by
    rw [ha, hb, Complex.ofReal_sub, Complex.ofReal_one, show 1+((x:ℂ)-1) = x by ring,
      show (1:ℂ)+ -1/2 = ((1/2:ℝ):ℂ) by norm_num,
      ← Complex.ofReal_log hp.le, ← Complex.ofReal_log (by norm_num)]
    have hx : Real.log x = Real.log n - e*Real.log 2 := by
      dsimp only [x]; rw [Real.log_div (by exact_mod_cast hn) (by positivity), Real.log_pow]
    rw [hx, Real.log_div one_ne_zero (by norm_num), Real.log_one]; push_cast; ring
  have hd : p + (e+1).log2 + 1 = d := by dsimp [d,pad]; omega
  have hev : interpret (natLog p n) = interpret (taylor d a) - (e:ℂ)*interpret (taylor d b) := by
    change interpret (taylor (p+(e+1).log2+1) a - realRat e * taylor (p+(e+1).log2+1) b) = _
    rw [hd, map_sub, map_mul, interpret_realRat, Rat.cast_natCast]
  rw [hlog, hev, show Complex.log (1+interpret a) - (e:ℂ)*Complex.log (1+interpret b) -
    (interpret (taylor d a) - (e:ℂ)*interpret (taylor d b)) =
    (Complex.log (1+interpret a) - interpret (taylor d a)) -
    (e:ℂ)*(Complex.log (1+interpret b) - interpret (taylor d b)) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (1/2:ℝ)^d + e*(1/2:ℝ)^d := by gcongr
    _ = (1/2:ℝ)^p * ((e+1) / 2^pad) := by rw [show d = p + pad from rfl, pow_add, div_pow]; simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by
      exact_mod_cast (Nat.lt_log2_self (n:=e+1)).le))

private theorem taylor_quarter {z : QR} (hz : ‖interpret z‖ ≤ 3/4) (p : ℕ) :
    ‖Complex.log (1+interpret z) - interpret (taylor (4*(p+2)) z)‖ ≤ (1/2:ℝ)^p := by
  apply (taylor_error (by norm_num) (by norm_num) hz _).trans
  calc
    _ ≤ 4 * (3/4:ℝ)^(4*(p+2)) := by
      rw [pow_succ, show (1:ℝ)-3/4=1/4 by norm_num, div_eq_mul_inv, show ((1/4:ℝ)⁻¹)=4 by norm_num]
      linarith [pow_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) (4*(p+2))]
    _ ≤ 4 * (1/2:ℝ)^(p+2) := by rw [pow_mul]; gcongr; norm_num
    _ = _ := by rw [pow_add]; ring

private def turn : QR := ⟨1/2, -1/2⟩
private def scaled (u v : ℕ) : QR := ⟨(u:ℚ) / max u v, (v:ℚ) / max u v⟩

private theorem interpret_turn : interpret turn = (1-I)/2 := by
  rw [turn, interpret_mk]; push_cast; ring

private theorem quarter_radius {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hside : x = 1 ∨ y = 1) : ‖((x:ℂ)+(y:ℂ)*I)*((1-I)/2)-1‖ ≤ 3/4 := by
  have hs : ‖((x:ℂ)+(y:ℂ)*I)*((1-I)/2)-1‖^2 = ((x+y)/2-1)^2 + ((y-x)/2)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re, Complex.mul_im, div_eq_mul_inv]; ring
  have h₁ := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h₂ := mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  rcases hside with rfl | rfl <;> nlinarith [hx.1,hy.1]

private theorem log_mul_rightHalf {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    Complex.log (z*w) = Complex.log z + Complex.log w := by
  apply Complex.log_mul (Complex.ne_zero_of_re_pos hz) (Complex.ne_zero_of_re_pos hw)
  have ha := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  exact ⟨by linarith, by linarith⟩

/-- Principal log of `(u+i*v)/16`. Rotation by `(1-i)/2` moves both log arguments
inside the Taylor disk. This formula only uses arithmetic over Gaussian rationals. -/
def gridLog (p u v : ℕ) : QR :=
  natLog p (max u v) - natLog p 16 +
    (taylor (4*(p+2)) (scaled u v * turn - 1) - taylor (4*(p+2)) (turn - 1))

/-- Absolute error of the rational grid logarithm in the first quadrant. -/
theorem gridLog_error (p u v : ℕ) (hu : 0 < u) :
    ‖Complex.log (vertical ((u:ℝ)/16) ((v:ℝ)/16)) - interpret (gridLog p u v)‖ ≤
      4*(1/2:ℝ)^p := by
  let m := max u v
  have hm : 0 < m := hu.trans_le (le_max_left _ _)
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  let x := (u:ℝ)/m
  let y := (v:ℝ)/m
  have hx : x ∈ Set.Icc 0 1 := ⟨by dsimp [x]; positivity,
    (div_le_one hmr).mpr (by exact_mod_cast le_max_left u v)⟩
  have hy : y ∈ Set.Icc 0 1 := ⟨by dsimp [y]; positivity,
    (div_le_one hmr).mpr (by exact_mod_cast le_max_right u v)⟩
  have hside : x = 1 ∨ y = 1 := by
    rcases le_total u v with h | h
    · right; change (v:ℝ)/(max u v:ℕ) = 1; rw [max_eq_right h, div_self (by exact_mod_cast (hu.trans_le h).ne')]
    · left; change (u:ℝ)/(max u v:ℕ) = 1; rw [max_eq_left h, div_self (by positivity)]
  let D := (1-I)/2
  let B := (1+I)
  let Y := (x:ℂ)+(y:ℂ)*I
  let U := Y*D
  have hs : interpret (scaled u v) = Y := by
    change interpret (⟨(u:ℚ)/m, (v:ℚ)/m⟩ : QR) = (((u:ℝ)/m:ℝ):ℂ) + (((v:ℝ)/m:ℝ):ℂ)*I
    simp only [interpret_mk, Rat.cast_div, Rat.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast]
  have hD : interpret turn = D := interpret_turn
  have hDB : D*B = 1 := by dsimp only [D,B]; ring_nf; norm_num
  have hxr : 0 < x := div_pos (by exact_mod_cast hu) hmr
  have hY : 0 < Y.re := by simpa [Y] using hxr
  have hU : 0 < U.re := by
    have h : U.re = (x+y)/2 := by simp [U,Y,D,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]; ring
    rw [h]; linarith [hy.1]
  have hrD : 0 < D.re := by norm_num [D,div_eq_mul_inv]
  have hrB : 0 < B.re := by norm_num [B]
  have hDU := log_mul_rightHalf hU hrB
  have hDB' := log_mul_rightHalf hrD hrB
  rw [hDB, Complex.log_one] at hDB'
  have hUB : U*B = Y := by rw [show U = Y*D from rfl, mul_assoc, hDB, mul_one]
  rw [hUB] at hDU
  have hscale : vertical ((u:ℝ)/16) ((v:ℝ)/16) = (((m:ℝ)/16:ℝ):ℂ)*Y := by
    dsimp only [vertical, Y, x, y]; push_cast; field_simp [Nat.ne_of_gt hm]
  have hlog : Complex.log (vertical ((u:ℝ)/16) ((v:ℝ)/16)) =
      ((Real.log (m:ℝ):ℝ):ℂ) - (Real.log 16:ℂ) + (Complex.log U - Complex.log D) := by
    rw [hscale, Complex.log_ofReal_mul (by positivity) (Complex.ne_zero_of_re_pos hY),
      Real.log_div hmr.ne' (by norm_num), Complex.ofReal_sub, hDU]
    linear_combination -hDB'
  have h₁ := natLog_error p m hm.ne'
  have h₂ := natLog_error p 16 (by decide)
  let a := scaled u v * turn - 1
  let b := turn - 1
  have ha : interpret a = U-1 := by simp only [a, U, map_sub,map_mul,map_one,hD,hs]
  have hb : interpret b = D-1 := by simp only [b, map_sub,map_one,hD]
  have h₃ := taylor_quarter (z:=a) (by rw [ha]; exact quarter_radius hx hy hside) p
  have h₄ := taylor_quarter (z:=b) (by
    rw [hb]; simpa [D] using quarter_radius (x:=1) (y:=0) (by simp) (by simp) (Or.inl rfl)) p
  rw [ha, show 1+(U-1)=U by ring] at h₃
  rw [hb, show 1+(D-1)=D by ring] at h₄
  let n := 4*(p+2)
  rw [hlog, gridLog, map_add, map_sub, map_sub]
  change ‖_ - (interpret (natLog p m) - interpret (natLog p 16) +
    (interpret (taylor n a) - interpret (taylor n b)))‖ ≤ _
  norm_cast at h₂
  have hdiff (a b c d A B C D : ℂ) : ‖a-b+(c-d) - (A-B+(C-D))‖ ≤
      ‖a-A‖ + ‖b-B‖ + (‖c-C‖+‖d-D‖) := by
    rw [show a-b+(c-d) - (A-B+(C-D)) = ((a-A)-(b-B))+((c-C)-(d-D)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  apply (hdiff ..).trans
  linarith

private def anchorRat (i : ℕ) : ℚ := ((1792 + 2*i : ℕ) : ℚ) + 1

/-- Exact Gaussian-rational Lagrange weight at the retained height `j/16`. -/
def rationalCoeff (j i : ℕ) : QR :=
  ∏ k ∈ (range 256).erase i,
    ((⟨2049, (j:ℚ)/16⟩ : QR) - realRat (anchorRat k)) * realRat (anchorRat i - anchorRat k)⁻¹

/-- The rational product evaluates to the same Lagrange weight on the complex grid. -/
theorem interpret_rationalCoeff (j i : ℕ) : interpret (rationalCoeff j i) =
    lagrangeCoeff (range 256) anchor i (vertical 2049 ((j:ℝ)/16)) := by
  have ha (k : ℕ) : (anchorRat k : ℂ) = anchor k := by
    simp only [anchorRat, anchor, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  rw [rationalCoeff, map_prod, lagrangeCoeff_eq_prod]
  apply prod_congr rfl; intro k _
  simp only [map_mul, map_sub, interpret_mk, interpret_realRat, Rat.cast_inv, Rat.cast_sub,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, ha, vertical, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv]

private theorem shift_grid (k j : ℕ) :
    vertical 3 ((j:ℝ)/16) + k = vertical ((16*(3+k:ℕ):ℕ)/16) ((j:ℝ)/16) := by
  simp [vertical]; ring

/-- Reference evaluator in Gaussian-rational arithmetic. At zero frequency use the
exact identity `logGamma 3 = log 2`, avoiding the interpolant at a coincident node. -/
def rationalNode (j : ℕ) : QR :=
  if j = 0 then natLog 320 2 else
    (∑ i ∈ range 256, rationalCoeff j i * natLog 3000 (1792+2*i).factorial) -
    ∑ k ∈ range 2046, gridLog 320 (16*(3+k)) j

private theorem norm_sum_sub_le {f g : ℕ → ℂ} {e : ℝ} {n : ℕ}
    (h : ∀ i ∈ range n, ‖f i - g i‖ ≤ e) :
    ‖(∑ i ∈ range n, f i) - ∑ i ∈ range n, g i‖ ≤ n * e := by
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum h).trans_eq (by simp))

/-- Elementary reference evaluated by the interval replay. At height zero use `log 2`. -/
noncomputable def referenceNode (j : ℕ) : ℂ :=
  if j = 0 then (Real.log 2 : ℂ) else approximation ((j:ℝ)/16)

/-- Analytic interpolation error, with the exact sample at height zero. -/
theorem referenceNode_error (j : ℕ) (hj : j < 8193) :
    ‖logGamma (vertical 3 ((j:ℝ)/16)) - referenceNode j‖ ≤ 1 / (2:ℝ)^280 := by
  by_cases hzero : j = 0
  · subst j; simp [referenceNode, zero_node]
  · simpa only [referenceNode, ite_eq_right hzero] using retained_node j hj

set_option exponentiation.threshold 4096 in
/-- Error from evaluating the elementary formula entirely in rational arithmetic.
This bound also permits an interval evaluator to isolate the exact dyadic numerator. -/
theorem referenceNode_sub_rationalNode_le (j : ℕ) (hj : j < 8193) :
    ‖referenceNode j - interpret (rationalNode j)‖ ≤ 1 / (2:ℝ)^307 := by
  by_cases hzero : j = 0
  · subst j
    simp only [referenceNode, rationalNode, ite_true]
    exact (natLog_error 320 2 (by decide)).trans (by norm_num)
  let t := (j:ℝ)/16
  have ht : |t| ≤ 512 := by
    rw [abs_of_nonneg (by dsimp [t]; positivity)]
    have h : (j:ℝ) ≤ 8192 := by exact_mod_cast (show j ≤ 8192 by omega)
    dsimp only [t]; linarith
  let L := fun i => lagrangeCoeff (range 256) anchor i (vertical 2049 t)
  let A := fun i : ℕ => (Real.log ((1792+2*i).factorial:ℝ) : ℂ)
  let a := fun i : ℕ => interpret (natLog 3000 (1792+2*i).factorial)
  let B := fun k : ℕ => Complex.log (vertical 3 t + k)
  let b := fun k : ℕ => interpret (gridLog 320 (16*(3+k)) j)
  have hA : ‖(∑ i ∈ range 256, L i * A i) - ∑ i ∈ range 256, L i * a i‖ ≤
      (256:ℕ) * ((1024:ℝ)^255 * (1/2:ℝ)^3000) := by
    apply norm_sum_sub_le; intro i hi
    rw [← mul_sub, norm_mul]
    exact mul_le_mul (norm_lagrangeCoeff_le hi ht)
      (natLog_error _ _ (Nat.factorial_pos _).ne') (norm_nonneg _) (by positivity)
  have hB : ‖(∑ k ∈ range 2046, B k) - ∑ k ∈ range 2046, b k‖ ≤
      (2046:ℕ) * (4 * (1/2:ℝ)^320) := by
    apply norm_sum_sub_le; intro k _
    dsimp only [B,b,t]; rw [shift_grid]
    exact gridLog_error _ _ _ (by positivity)
  have he : interpret (rationalNode j) =
      (∑ i ∈ range 256, L i * a i) - ∑ k ∈ range 2046, b k := by
    simp only [rationalNode, ite_eq_right hzero, map_sub, map_sum, map_mul, interpret_rationalCoeff, L,a,b,t]
  have hd (u v x y : ℂ) : (u-v)-(x-y) = (u-x)-(v-y) := by ring
  have ha : approximation t = (∑ i ∈ range 256, L i * A i) - ∑ k ∈ range 2046, B k := rfl
  rw [referenceNode, ite_eq_right hzero, he, ha, hd]
  apply ((norm_sub_le _ _).trans (add_le_add hA hB)).trans
  norm_num

set_option exponentiation.threshold 512 in
/-- Absolute complex-norm error of the rational center at every retained node. -/
theorem rationalNode_error (j : ℕ) (hj : j < 8193) :
    ‖logGamma (vertical 3 ((j:ℝ)/16)) - interpret (rationalNode j)‖ ≤ 1 / (2:ℝ)^279 := by
  calc
    _ ≤ ‖logGamma (vertical 3 ((j:ℝ)/16)) - referenceNode j‖ +
        ‖referenceNode j - interpret (rationalNode j)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ 1/(2:ℝ)^280 + 1/(2:ℝ)^307 := add_le_add (referenceNode_error j hj)
      (referenceNode_sub_rationalNode_le j hj)
    _ ≤ _ := by norm_num

/-- Integer numerators of the real and imaginary centers, with denominator `2^272`. -/
def dyadicNode (j : ℕ) : ℤ × ℤ :=
  let z := rationalNode j
  (round (z.re * (2:ℚ)^272), round (z.im * (2:ℚ)^272))

private theorem dyadic_round_error (x : ℚ) (p : ℕ) :
    |(x:ℝ) - (round (x * (2:ℚ)^p) : ℝ) / (2:ℝ)^p| ≤ (1/2) / (2:ℝ)^p := by
  have h : |x * (2:ℚ)^p - (round (x * (2:ℚ)^p) : ℚ)| ≤ 1/2 := abs_sub_round _
  have h' : |(x:ℝ) * (2:ℝ)^p - (round (x * (2:ℚ)^p) : ℝ)| ≤ 1/2 := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_intCast, Rat.cast_div, Rat.cast_one] using (Rat.cast_le (K:=ℝ)).mpr h
  have hp : 0 < (2:ℝ)^p := by positivity
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right h' hp.le

private theorem interpret_coords (z : QR) :
    (interpret z).re = (z.re:ℝ) ∧ (interpret z).im = (z.im:ℝ) := by
  obtain ⟨x,y⟩ := z
  simp [interpret_mk]

set_option exponentiation.threshold 512 in
/-- A closed, rational rectangle for each retained value. Both coordinates have radius `2^-272`. -/
theorem dyadicNode_error (j : ℕ) (hj : j < 8193) :
    |(logGamma (vertical 3 ((j:ℝ)/16))).re - ((dyadicNode j).1 : ℝ) / (2:ℝ)^272| ≤ 1/(2:ℝ)^272 ∧
    |(logGamma (vertical 3 ((j:ℝ)/16))).im - ((dyadicNode j).2 : ℝ) / (2:ℝ)^272| ≤ 1/(2:ℝ)^272 := by
  have h := rationalNode_error j hj
  have hbudget : 1/(2:ℝ)^279 + (1/2)/(2:ℝ)^272 ≤ 1/(2:ℝ)^272 := by norm_num
  have hpart (u : ℝ) (x : ℚ) (hu : |u - (x:ℝ)| ≤ 1/(2:ℝ)^279) :
      |u - (round (x * (2:ℚ)^272) : ℝ) / (2:ℝ)^272| ≤ 1/(2:ℝ)^272 := by
    exact (abs_sub_le _ (x:ℝ) _).trans ((add_le_add hu (dyadic_round_error x _)).trans hbudget)
  obtain ⟨hr,hi⟩ := interpret_coords (rationalNode j)
  constructor
  · apply hpart
    simpa only [sub_re, hr] using (Complex.abs_re_le_norm _).trans h
  · apply hpart
    simpa only [sub_im, hi] using (Complex.abs_im_le_norm _).trans h

private theorem round_eq_of_dyadic_cell (p : ℕ) {x : ℚ} {n : ℤ}
    (h : |(x : ℝ) - (n : ℝ) / (2 : ℝ)^p| < (1/2 : ℝ) / (2 : ℝ)^p) :
    round (x * (2 : ℚ)^p) = n := by
  have hp : 0 < (2 : ℝ)^p := by positivity
  rw [sub_div' hp.ne', abs_div, abs_of_pos hp, div_lt_div_iff_of_pos_right hp] at h
  have hq : |x * (2 : ℚ)^p - (n : ℚ)| < 1 / 2 := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_intCast, Rat.cast_div, Rat.cast_one] using h
  obtain ⟨lower, upper⟩ := abs_lt.mp hq
  exact round_eq_iff.mpr ⟨by linarith, by linarith⟩

private theorem round_eq_of_reference_cell (p : ℕ) (u e : ℝ) (x : ℚ) (n : ℤ)
    (hx : |u - (x : ℝ)| ≤ e)
    (hcell : |u - (n : ℝ) / (2 : ℝ)^p| + e < (1/2 : ℝ) / (2 : ℝ)^p) :
    round (x * (2 : ℚ)^p) = n := by
  apply round_eq_of_dyadic_cell p
  calc
    |(x : ℝ) - (n : ℝ) / (2 : ℝ)^p| ≤ |(x : ℝ) - u| + |u - (n : ℝ) / (2 : ℝ)^p| :=
      abs_sub_le _ u _
    _ = |u - (n : ℝ) / (2 : ℝ)^p| + |u - (x : ℝ)| := by
      rw [abs_sub_comm (x : ℝ) u, add_comm]
    _ ≤ |u - (n : ℝ) / (2 : ℝ)^p| + e := add_le_add_right hx _
    _ < (1/2 : ℝ) / (2 : ℝ)^p := hcell

private theorem rounded_pair_eq_of_norm (p : ℕ) (e : ℝ) (w : ℂ) (z : QR) (a b : ℤ)
    (he : ‖w - interpret z‖ ≤ e)
    (hre : |w.re - (a : ℝ) / (2 : ℝ)^p| + e < (1/2 : ℝ) / (2 : ℝ)^p)
    (him : |w.im - (b : ℝ) / (2 : ℝ)^p| + e < (1/2 : ℝ) / (2 : ℝ)^p) :
    (round (z.re * (2 : ℚ)^p), round (z.im * (2 : ℚ)^p)) = (a, b) := by
  obtain ⟨realCoord, imagCoord⟩ := interpret_coords z
  have hr : |w.re - (z.re : ℝ)| ≤ e := by
    simpa only [sub_re, realCoord] using (Complex.abs_re_le_norm _).trans he
  have hi : |w.im - (z.im : ℝ)| ≤ e := by
    simpa only [sub_im, imagCoord] using (Complex.abs_im_le_norm _).trans he
  rw [round_eq_of_reference_cell p w.re e z.re a hr hre,
    round_eq_of_reference_cell p w.im e z.im b hi him]

set_option maxRecDepth 8192 in
/-- Identify a literal table row from two strict rounding-cell bounds on the elementary
reference value. The margin in each hypothesis pays for its rational evaluation error. -/
theorem dyadicNode_eq_of_reference_margin (j : ℕ) (hj : j < 8193) (a b : ℤ)
    (hre : |(referenceNode j).re - (a : ℝ) / (2 : ℝ)^272| + 1 / (2 : ℝ)^307 <
      (1/2 : ℝ) / (2 : ℝ)^272)
    (him : |(referenceNode j).im - (b : ℝ) / (2 : ℝ)^272| + 1 / (2 : ℝ)^307 <
      (1/2 : ℝ) / (2 : ℝ)^272) :
    dyadicNode j = (a, b) := by
  simp only [dyadicNode]
  with_reducible
    exact rounded_pair_eq_of_norm 272 (1 / (2 : ℝ)^307) (referenceNode j) (rationalNode j) a b
      (referenceNode_sub_rationalNode_le j hj) hre him

set_option maxRecDepth 2048 in
set_option maxHeartbeats 500000 in
/-- Both integer numerators of the zero-frequency row, checked by kernel reduction. -/
theorem dyadicNode_zero : dyadicNode 0 =
    (5259982286749126417595361146064736782515612392593158740778868244835202300390401976, 0) := by
  decide +kernel

end Fujii.Tangency.BlockGamma
