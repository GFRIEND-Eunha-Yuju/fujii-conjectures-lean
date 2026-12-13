import Fujii.SharpnessHardySignsExp

/-! Rational certificates for the complex factors of a tangency mesh sample. -/

open Finset Complex
open Fujii.SharpnessHardySigns (Gaussian point mulDiv mulDiv_error integerExp integerExp_error)
open Fujii.SharpnessFine.PairBounds (ediv_error)

namespace Fujii.Tangency.SignedFixedPoint
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

/-- Common denominator for real and imaginary parts and for all output errors. -/
def unit : ℤ := 10^24

def expUnit : ℤ := 2^160

theorem unit_pos : 0 < unit := by decide

theorem unit_posR : (0:ℝ) < unit := by exact_mod_cast unit_pos

theorem expUnit_pos : 0 < expUnit := by decide

/-- Integer one-norm of a Gaussian integer. -/
def mass (a : Gaussian) : ℤ := |a.1| + |a.2|

theorem mass_nonneg (a : Gaussian) : 0 ≤ mass a := by unfold mass; positivity

theorem mass_nonnegR (a : Gaussian) : (0:ℝ) ≤ mass a := by exact_mod_cast mass_nonneg a

theorem norm_point_le_mass (a : Gaussian) {d : ℤ} (hd : 0 < d) :
    ‖point a d‖ ≤ (mass a : ℝ) / d := by
  have hd' : (0:ℝ) ≤ d := by exact_mod_cast hd.le
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_eq
  simp [point, mass, abs_div, abs_of_nonneg hd', add_div]

theorem floor_le (u d : ℤ) (hd : 0 < d) : (u:ℝ)/d ≤ ((u/d:ℤ):ℝ) + 1 := by
  have h := (abs_le.mp (ediv_error u hd)).2
  linarith only [h]

/-- Pointwise product radius in units of `unit⁻¹`. -/
def productRadius (a b : Gaussian) (ea eb : ℤ) : ℤ :=
  (ea * (mass b + eb) + mass a * eb) / unit + 3

theorem product_sound (a b : Gaussian) {za zb : ℂ} {ea eb : ℤ}
    (ha : ‖za - point a unit‖ ≤ (ea:ℝ)/unit) (hb : ‖zb - point b unit‖ ≤ (eb:ℝ)/unit) :
    ‖za*zb - point (mulDiv a b unit) unit‖ ≤ (productRadius a b ea eb : ℝ)/unit := by
  have hu := unit_posR
  have ha0 := (norm_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  have hzb : ‖zb‖ ≤ ((mass b:ℝ) + eb)/unit := by
    rw [add_div]
    have h := norm_le_insert' zb (point b unit)
    linarith only [h,hb,norm_point_le_mass b unit_pos]
  have hx : ‖za*zb - point a unit*point b unit‖ ≤
      ((ea:ℝ)/unit)*(((mass b:ℝ)+eb)/unit) + ((mass a:ℝ)/unit)*((eb:ℝ)/unit) := by
    rw [show za*zb - point a unit*point b unit =
      (za-point a unit)*zb + point a unit*(zb-point b unit) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul ha hzb (norm_nonneg _) ha0)
      (mul_le_mul (norm_point_le_mass a unit_pos) hb (norm_nonneg _) (div_nonneg (mass_nonnegR a) hu.le))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (point a unit * point b unit) _).trans
  apply (add_le_add hx (mulDiv_error a b unit_pos unit_pos)).trans
  have h := floor_le (ea * (mass b + eb) + mass a * eb) unit unit_pos
  push_cast at h
  rw [show (ea:ℝ)/unit * (((mass b:ℝ)+eb)/unit) + (mass a:ℝ)/unit * ((eb:ℝ)/unit) + 2/unit =
    ((((ea:ℝ)*((mass b:ℝ)+eb)+(mass a:ℝ)*eb)/unit)+2)/unit by ring]
  apply (div_le_div_iff_of_pos_right hu).2
  unfold productRadius
  push_cast
  linarith only [h]

def quarterCenter : ℤ := 1876605248863629054235789642523764417703022462742

private def quarterTaylor : ℚ := ∑ a ∈ range 40, (1/4:ℚ)^a/a.factorial

private theorem quarterTaylor_check : |quarterTaylor - (quarterCenter:ℚ)/expUnit| ≤ 1/(2:ℚ)^139 := by
  decide +kernel

private theorem quarter_error : |Real.exp (1/4) - (quarterCenter:ℝ)/expUnit| ≤ 1/(2:ℝ)^110 := by
  have ht : |Real.exp (1/4) - (quarterTaylor:ℝ)| ≤ 1/(2:ℝ)^139 := by
    have h := Real.exp_bound (x := (1:ℝ)/4) (by norm_num) (n := 40) (by decide)
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at h
    rw [quarterTaylor]
    push_cast
    apply h.trans
    norm_num [Nat.factorial]
  have hq : |(quarterTaylor:ℝ) - (quarterCenter:ℝ)/expUnit| ≤ 1/(2:ℝ)^139 := by
    have h : (↑(|quarterTaylor - (quarterCenter:ℚ)/expUnit|) : ℝ) ≤
        (↑((1/(2:ℚ)^139) : ℚ) : ℝ) := Rat.cast_le.mpr quarterTaylor_check
    push_cast at h
    exact h
  calc
    _ ≤ |Real.exp (1/4) - (quarterTaylor:ℝ)| + |(quarterTaylor:ℝ) - (quarterCenter:ℝ)/expUnit| :=
      abs_sub_le _ _ _
    _ ≤ _ := (add_le_add ht hq).trans (by norm_num)

/-- The argument is translated by `-1/4`; multiply the answer by `exp(1/4)`. -/
def expCenter (a : Gaussian) (d : ℤ) : Gaussian :=
  mulDiv (mulDiv (integerExp a d expUnit 9 64) (quarterCenter,0) expUnit) (unit,0) expUnit

theorem point_real_self {d : ℤ} (hd : 0 < d) : point (d,0) d = 1 := by
  have h : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  apply Complex.ext <;> simp [point,h]

theorem expCenter_sound (a : Gaussian) {d : ℤ} (hd : 0 < d)
    (ha : a.1 ≤ 0) (hm : mass a ≤ 128*d) :
    ‖Complex.exp (point a d + (1/4:ℂ)) - point (expCenter a d) unit‖ ≤ 3/(unit:ℝ) := by
  let v := integerExp a d expUnit 9 64
  let f := Complex.exp (point a d)
  let b : Gaussian := (quarterCenter,0)
  let s := mulDiv v b expUnit
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he : (0:ℝ) < expUnit := by exact_mod_cast expUnit_pos
  have hr : (point a d).re ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha) hd'.le
  have hn : ‖point a d‖ ≤ 128 := by
    apply (norm_point_le_mass a hd).trans
    exact (div_le_iff₀ hd').mpr (by exact_mod_cast hm)
  have hv : ‖f - point v expUnit‖ ≤ 1/(2:ℝ)^110 :=
    integerExp_error a hd expUnit_pos 9 64 hn hr (by norm_num) (by norm_num [expUnit]) (by norm_num)
  have hf : ‖f‖ ≤ 1 := by change ‖Complex.exp _‖ ≤ _; rwa [Complex.norm_exp, Real.exp_le_one_iff]
  have hvn : ‖point v expUnit‖ ≤ 2 := by
    have h := norm_le_insert' (point v expUnit) f
    rw [norm_sub_rev] at h
    linarith only [h,hv,hf,show (1:ℝ)/2^110 ≤ 1 by norm_num]
  have hb : point b expUnit = (((quarterCenter:ℝ)/expUnit : ℝ):ℂ) := by
    apply Complex.ext <;> simp [b,point]
  have hof : Complex.exp (1/4:ℂ) = (Real.exp (1/4):ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      (Complex.ofReal_exp (1/4)).symm
  have hbe : ‖Complex.exp (1/4:ℂ) - point b expUnit‖ ≤ 1/(2:ℝ)^110 := by
    rw [hof,hb,← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
    exact quarter_error
  have hb2 : ‖Complex.exp (1/4:ℂ)‖ ≤ 2 := by
    rw [hof,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hprod : ‖f*Complex.exp (1/4:ℂ) - point v expUnit*point b expUnit‖ ≤ 4/(2:ℝ)^110 := by
    rw [show f*Complex.exp (1/4:ℂ) - point v expUnit*point b expUnit =
        (f-point v expUnit)*Complex.exp (1/4:ℂ) + point v expUnit*(Complex.exp (1/4:ℂ)-point b expUnit) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul hv hb2 (norm_nonneg _) (by positivity))
      (mul_le_mul hvn hbe (norm_nonneg _) (by norm_num))).trans_eq
    ring
  rw [Complex.exp_add]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (point v expUnit*point b expUnit) _).trans
  apply (add_le_add hprod (norm_sub_le_norm_sub_add_norm_sub _ (point s expUnit) _)).trans
  have hround := mulDiv_error s (unit,0) expUnit_pos unit_pos
  rw [point_real_self unit_pos,mul_one] at hround
  exact (add_le_add le_rfl (add_le_add (mulDiv_error v b expUnit_pos expUnit_pos) hround)).trans
    (by norm_num [expUnit,unit])

/-- Integer radius including the exponential perturbation on a complete face of the box. -/
def expRadius (v : Gaussian) (δ : ℤ) : ℤ := (101 * (mass v + 3) * δ)/(100*unit) + 4

theorem exp_perturbed_sound (v : Gaussian) {z z0 : ℂ} {δ : ℤ}
    (hv : ‖Complex.exp z0 - point v unit‖ ≤ 3/(unit:ℝ))
    (hz : ‖z-z0‖ ≤ (δ:ℝ)/unit) (hδ : 100*δ ≤ unit) :
    ‖Complex.exp z - point v unit‖ ≤ (expRadius v δ:ℝ)/unit := by
  have hδ' : (δ:ℝ)/unit ≤ 1/100 := by
    apply (div_le_iff₀ unit_posR).2
    have h : 100*(δ:ℝ) ≤ (unit:ℝ) := by exact_mod_cast hδ
    linarith only [h]
  have hn := (norm_nonneg _).trans hz
  have hnear : ‖Complex.exp (z-z0)-1‖ ≤ (101:ℝ)/100 * ((δ:ℝ)/unit) := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := z-z0) ((hz.trans hδ').trans (by norm_num))
    have h2 : ‖z-z0‖^2 ≤ (1/100:ℝ) * ((δ:ℝ)/unit) := by
      rw [pow_two]
      exact mul_le_mul (hz.trans hδ') hz (norm_nonneg _) (by norm_num)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Complex.exp (z-z0)-1) (z-z0) 0
    rw [sub_zero,sub_zero] at h3
    linarith only [h,h2,h3,hz]
  have hb : ‖Complex.exp z0‖ ≤ ((mass v:ℝ)+3)/unit := by
    rw [add_div]
    have h := norm_le_insert' (Complex.exp z0) (point v unit)
    linarith only [h,hv,norm_point_le_mass v unit_pos]
  have hdiff : Complex.exp z - Complex.exp z0 = Complex.exp z0 * (Complex.exp (z-z0) - 1) := by
    rw [mul_sub,← Complex.exp_add,show z0+(z-z0)=z by ring,mul_one]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp z0) _).trans
  rw [hdiff,norm_mul]
  apply (add_le_add (mul_le_mul hb hnear (norm_nonneg _)
    (div_nonneg (add_nonneg (mass_nonnegR v) (by norm_num)) unit_posR.le)) hv).trans
  have h := floor_le (101*(mass v+3)*δ) (100*unit) (mul_pos (by norm_num) unit_pos)
  push_cast at h
  rw [show ((mass v:ℝ)+3)/unit*(101/100*((δ:ℝ)/unit))+3/unit =
      ((101*((mass v:ℝ)+3)*δ)/(100*unit)+3)/unit by ring]
  apply (div_le_div_iff_of_pos_right unit_posR).2
  unfold expRadius
  push_cast
  linarith only [h]

end Fujii.Tangency.SignedFixedPoint
