import Fujii.TangencyCertificate
import Fujii.SharpnessHardySignsExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Fixed-point rotation of the signed prime terms on the tangency mesh. -/
open Finset Complex
open Fujii.SharpnessHardySigns (Gaussian point plus mulDiv integerExp integerExp_error mulDiv_error)
open Fujii.SharpnessFine.PairBounds (ediv_error)
namespace Fujii.Tangency.MeshPrimes

/-- Internal fixed-point denominator. Output coordinates use `10^24`. -/
def scale : ℤ := 2^160

theorem scale_pos : 0 < scale := by decide

structure Seed where
  prime : ℕ
  logNum : ℤ
  rotor : Gaussian
  deriving Inhabited

/-- Exactly the unnormalized complex prime factor in `Certificate.node`. -/
noncomputable def polynomial (j : ℕ) : ℂ := ∑ p ∈ Certificate.primes,
  (primeCoeff p : ℂ) * Complex.exp (vertical 3 ((j:ℝ)/16) * Real.log (scaleCenter/p))

theorem polynomial_character (j : ℕ) : polynomial j = ∑ p ∈ Certificate.primes,
    chi4 (p : ZMod 4) * Complex.exp (vertical 3 ((j:ℝ)/16) * Real.log (scaleCenter/p)) := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨hm,hp'⟩ := mem_filter.mp hp
  rw [primeCoeff_cast hp' (mem_Icc.mp hm).1]

noncomputable def amplitude (p : ℕ) : ℝ := primeCoeff p * (scaleCenter / p)^3
noncomputable def phase (p : ℕ) : ℂ := Complex.exp (I * ((Real.log (scaleCenter / p)/16 : ℝ) : ℂ))
noncomputable def term (p j : ℕ) : ℂ := (amplitude p : ℂ) * phase p ^ j

theorem phase_norm (p : ℕ) : ‖phase p‖ = 1 := by rw [phase, mul_comm, norm_exp_ofReal_mul_I]

theorem polynomial_eq_terms (j : ℕ) : polynomial j = ∑ p ∈ Certificate.primes, term p j := by
  apply sum_congr rfl
  intro p hp
  have h3 := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hpos : 0 < scaleCenter / (p:ℝ) := div_pos (by norm_num [scaleCenter]) (by exact_mod_cast (show 0 < p by omega))
  unfold term amplitude phase
  push_cast
  rw [← Complex.exp_nat_mul, show vertical 3 ((j:ℝ)/16) * (Real.log (scaleCenter / ↑p) : ℂ) =
      3 * (Real.log (scaleCenter / ↑p) : ℂ) + j * (I * (Real.log (scaleCenter / ↑p) / 16)) by
        simp only [vertical, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]; ring,
      Complex.exp_add, show (3:ℂ) = ((3:ℕ):ℂ) by norm_num, Complex.exp_nat_mul,
      ← Complex.ofReal_exp, Real.exp_log hpos]
  push_cast
  ring

theorem amplitude_bound {p : ℕ} (hp : p ∈ Certificate.primes) : |amplitude p| ≤ 3 := by
  have h3 := (mem_Icc.mp (mem_filter.mp hp).1).1
  have h3' : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hpos : 0 < (p:ℝ) := by linarith
  have hq : 0 ≤ scaleCenter / (p:ℝ) := div_nonneg (by norm_num [scaleCenter]) hpos.le
  have hu : scaleCenter/(p:ℝ) ≤ 4/3 := (div_le_iff₀ hpos).mpr (by norm_num [scaleCenter]; linarith)
  rw [amplitude, abs_mul, abs_pow, abs_of_nonneg hq]
  calc
    _ ≤ 1 * (4/3 : ℝ)^3 := mul_le_mul (abs_primeCoeff_le _) (pow_le_pow_left₀ hq hu _) (by positivity) (by norm_num)
    _ ≤ 3 := by norm_num

/-- The sign convention here includes the even residue. -/
def coeff (p : ℕ) : ℤ := if p % 2 = 0 then 0 else if p % 4 = 1 then 1 else -1

theorem coeff_eq_primeCoeff {p : ℕ} (hp : p ∈ Certificate.primes) : (coeff p : ℝ) = primeCoeff p := by
  obtain ⟨hm, hp'⟩ := mem_filter.mp hp
  rw [primeCoeff, ite_eq_left ⟨hp', (mem_Icc.mp hm).1⟩, ZMod.χ₄_nat_eq_if_mod_four]
  unfold coeff
  split_ifs <;> norm_num

/-- Signed rational cubic weight rounded down at index zero. -/
def initial (p : ℕ) : Gaussian := ((coeff p * 39734443^3 * scale) / ((10^7:ℤ)*p)^3, 0)

theorem initial_error {p : ℕ} (hp : p ∈ Certificate.primes) :
    ‖term p 0 - point (initial p) scale‖ ≤ 1/(scale:ℝ) := by
  have h3 := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hp0 : (0:ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hr := ediv_error (coeff p * 39734443^3 * scale) (v:=((10^7:ℤ)*p)^3) (by positivity)
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have hpr : (0:ℝ) < p := by exact_mod_cast hp0
  have he : (amplitude p)*scale = ((coeff p * 39734443^3 * scale:ℤ):ℝ) / ((((10^7:ℤ)*p)^3:ℤ):ℝ) := by
    push_cast; rw [coeff_eq_primeCoeff hp, amplitude,scaleCenter]; ring
  have hg : point (initial p) scale = (((initial p).1:ℝ)/(scale:ℝ):ℝ) := by
    apply Complex.ext <;> simp [point, initial]
  rw [term, pow_zero,mul_one,hg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show amplitude p - ((initial p).1:ℝ)/scale = ((amplitude p)*scale - ((initial p).1:ℝ))/scale by field_simp,
      he, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hr hs.le

/-- Each logarithm witness encloses the signed logarithm before division by 16. -/
def LogOK (p : ℕ) (q : ℤ) : Prop := |Real.log (scaleCenter / p) - (q:ℝ)/scale| ≤ 1/2^130

theorem logOK_of_exp {p : ℕ} {q : ℤ} (hp : 0 < p)
    (hl : Real.exp ((q:ℝ)/scale - 1/2^130) ≤ scaleCenter / p)
    (hu : scaleCenter / p ≤ Real.exp ((q:ℝ)/scale + 1/2^130)) : LogOK p q := by
  have h : 0 < scaleCenter/(p:ℝ) := div_pos (by norm_num [scaleCenter]) (by exact_mod_cast hp)
  have h₁ := (Real.le_log_iff_exp_le h).mpr hl
  have h₂ := (Real.log_le_iff_le_exp h).mpr hu
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- Check the fixed-point rotor against the exponential and the closed unit disk. -/
def rotorCheck (r : Seed) : Bool :=
  let u := integerExp (0,r.logNum) (16*scale) scale 3 46
  decide (|r.logNum| ≤ 8*scale ∧ r.rotor.1^2+r.rotor.2^2 ≤ scale^2 ∧
    |u.1-r.rotor.1| + |u.2-r.rotor.2| ≤ 2^30)

private theorem unit_lipschitz (x y : ℝ) : ‖Complex.exp (I*x) - Complex.exp (I*y)‖ ≤ |x-y| := by
  have he : Complex.exp (I*(x:ℂ)) = Complex.exp (I*(y:ℂ)) * Complex.exp (I*((x-y:ℝ):ℂ)) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [he, ← mul_sub_one, norm_mul, mul_comm I (y:ℂ), norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The integer test certifies a contraction and its complex approximation error. -/
theorem rotor_sound {r : Seed} (hl : LogOK r.prime r.logNum) (hc : rotorCheck r = true) :
    ‖point r.rotor scale‖ ≤ 1 ∧ ‖phase r.prime - point r.rotor scale‖ ≤ 1/2^120 := by
  simp only [rotorCheck, decide_eq_true_eq] at hc
  obtain ⟨hq, hu, he⟩ := hc
  have hs : (0:ℝ) < scale := by exact_mod_cast scale_pos
  have hu' : (r.rotor.1:ℝ)^2+(r.rotor.2:ℝ)^2 ≤ (scale:ℝ)^2 := by exact_mod_cast hu
  constructor
  · have h : ‖point r.rotor scale‖^2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; change _ / _ * (_ / _) + _ / _ * (_ / _) ≤ 1
      calc
        _ = ((r.rotor.1:ℝ)^2+(r.rotor.2:ℝ)^2)/(scale:ℝ)^2 := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr hu'
    nlinarith only [h]
  · let a : Gaussian := (0,r.logNum)
    let d : ℤ := 16*scale
    let c := integerExp a d scale 3 46
    let y : ℝ := (r.logNum:ℝ)/scale/16
    have hy : point a d = I*(y:ℂ) := by apply Complex.ext <;> simp [a,d,y,point,Complex.mul_re,Complex.mul_im]; ring
    have hq' : |(r.logNum:ℝ)| ≤ 8*(scale:ℝ) := by exact_mod_cast hq
    have hn : ‖point a d‖ ≤ (1/2:ℝ) := by
      rw [hy,norm_mul,Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,one_mul]
      simp only [y,abs_div,abs_of_pos hs,show |(16:ℝ)|=16 by norm_num]
      apply (div_le_iff₀ (by norm_num)).mpr; apply (div_le_iff₀ hs).mpr; linarith only [hq']
    have hcalc : ‖Complex.exp (point a d) - point c scale‖ ≤ 1/(2:ℝ)^140 :=
      integerExp_error a (mul_pos (by norm_num) scale_pos) scale_pos 3 46 hn (by simp [a,point]) (by norm_num)
        (by norm_num [scale]) (by norm_num)
    have he' : |(c.1:ℝ)-r.rotor.1|+|(c.2:ℝ)-r.rotor.2| ≤ 2^30 := by exact_mod_cast he
    have hdisk : ‖point c scale - point r.rotor scale‖ ≤ 2^30/(scale:ℝ) := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      simp only [point,Complex.sub_re,Complex.sub_im, ← sub_div,abs_div,abs_of_pos hs, ← add_div]
      exact div_le_div_of_nonneg_right he' hs.le
    have harg : ‖phase r.prime - Complex.exp (point a d)‖ ≤ (1/(2:ℝ)^130)/16 := by
      rw [phase,hy]; apply (unit_lipschitz _ _).trans
      rw [show Real.log (scaleCenter / r.prime) / 16 - y = (Real.log (scaleCenter / r.prime) - (r.logNum:ℝ)/scale)/16 by dsimp [y]; ring,
        abs_div, show |(16:ℝ)|=16 by norm_num]; exact div_le_div_of_nonneg_right hl (by norm_num)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (point a d)) _).trans
    apply (add_le_add harg ((norm_sub_le_norm_sub_add_norm_sub _ (point c scale) _).trans (add_le_add hcalc hdisk))).trans
    norm_num [scale]

/-- One fixed-point state per prime. The base state already carries its signed weight. -/
def orbit (r : Seed) : ℕ → Gaussian
  | 0 => initial r.prime
  | j+1 => mulDiv r.rotor (orbit r j) scale

noncomputable def termBudget (j : ℕ) : ℝ := 1/(scale:ℝ) + j*(3/(2:ℝ)^120 + 2/(scale:ℝ))

theorem orbit_error {r : Seed} (hp : r.prime ∈ Certificate.primes) (hl : LogOK r.prime r.logNum)
    (hc : rotorCheck r = true) (j : ℕ) : ‖term r.prime j - point (orbit r j) scale‖ ≤ termBudget j := by
  obtain ⟨hunit, hrot⟩ := rotor_sound hl hc
  induction j with
  | zero => simpa [termBudget, orbit] using initial_error hp
  | succ j ih =>
    let t := term r.prime j
    let u := point r.rotor scale
    let v := point (orbit r j) scale
    have ht : ‖t‖ ≤ 3 := by simpa [t,term,norm_mul,norm_pow,phase_norm,Complex.norm_real,Real.norm_eq_abs] using amplitude_bound hp
    have hstep : term r.prime (j+1) = phase r.prime * t := by dsimp [t,term]; rw [pow_succ]; ring
    have hm : ‖phase r.prime * t - u*v‖ ≤ (1/(2:ℝ)^120)*3 + 1*termBudget j := by
      rw [show phase r.prime*t-u*v=(phase r.prime-u)*t + u*(t-v) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul hrot ht (norm_nonneg _) (by positivity))
        (mul_le_mul hunit ih (norm_nonneg _) (by norm_num))
    rw [hstep]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (u*v) _).trans
    exact (add_le_add hm (mulDiv_error r.rotor (orbit r j) scale_pos scale_pos)).trans_eq (by simp [termBudget]; ring)

end Fujii.Tangency.MeshPrimes
