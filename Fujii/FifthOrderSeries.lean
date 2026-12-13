import Fujii.FifthOrderDensity
import Mathlib.Analysis.Convolution

/-! Positive forward convolution powers, indexed starting with one jump. -/
noncomputable section
open Set Filter MeasureTheory Finset
namespace Fujii.FifthOrder

def jumpPower : ℕ → ℝ → ℝ
  | 0 => jump
  | n+1 => fun u => ∫ v in Ioo 0 u, jumpPower n v * jump (u-v)

def jumpSeries (u : ℝ) : ℝ := ∑' n : ℕ, jumpPower n u / (n+1).factorial

lemma measurable_jumpPower (n : ℕ) : Measurable (jumpPower n) := by
  induction n with
  | zero => exact measurable_jump
  | succ n ih =>
    let s := {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1}
    have hs : MeasurableSet s := by
      change MeasurableSet ({z : ℝ × ℝ | 0 < z.2} ∩ {z : ℝ × ℝ | z.2 < z.1})
      exact (measurableSet_lt (measurable_const (a:=0)) measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
    let f := s.indicator (fun z : ℝ × ℝ => jumpPower n z.2 * jump (z.1-z.2))
    have hm : Measurable f := ((ih.comp measurable_snd).mul (measurable_jump.comp (measurable_fst.sub measurable_snd))).indicator hs
    convert hm.stronglyMeasurable.integral_prod_right' (ν:=volume) |>.measurable using 1
    funext u
    change (∫ v in Ioo 0 u, jumpPower n v * jump (u-v)) = _
    rw [← integral_indicator measurableSet_Ioo]; rfl

lemma measurable_jumpSeries : Measurable jumpSeries :=
  Measurable.tsum fun n => (measurable_jumpPower n).div_const _

lemma jumpPower_bounds (n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 ≤ jumpPower n u ∧ jumpPower n u ≤ (7/32:ℝ)^(n+1) * u^n / n.factorial := by
  induction n generalizing u with
  | zero => simpa [jumpPower] using And.intro (jump_bounds hu).1.le (jump_bounds hu).2.1
  | succ n ih =>
    let b : ℝ := 7/32
    let C := b^(n+2) / n.factorial
    have hi : IntegrableOn (fun v : ℝ => C*v^n) (Ioo 0 u) :=
      ((continuous_const.mul (continuous_pow n)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hp (v : ℝ) (hv : v ∈ Ioo 0 u) : 0 ≤ jumpPower n v * jump (u-v) := mul_nonneg (ih hv.1).1 (jump_bounds (sub_pos.mpr hv.2)).1.le
    have hb (v : ℝ) (hv : v ∈ Ioo 0 u) : jumpPower n v * jump (u-v) ≤ C*v^n := by
      have hv0 := hv.1
      calc _ ≤ (b^(n+1)*v^n/n.factorial)*b := mul_le_mul (ih hv.1).2 (jump_bounds (sub_pos.mpr hv.2)).2.1 (jump_bounds (sub_pos.mpr hv.2)).1.le (by dsimp [b]; positivity)
           _ = _ := by dsimp [C]; rw [pow_succ b (n+1)]; ring
    refine ⟨setIntegral_nonneg measurableSet_Ioo hp, ?_⟩
    calc jumpPower (n+1) u ≤ ∫ v in Ioo 0 u, C*v^n := integral_mono_of_nonneg ((ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono hp) hi ((ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono hb)
         _ = _ := by
           rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_const_mul, integral_pow]
           simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow, sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; dsimp [C,b]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma factorial_ge_two_pow (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ, Nat.factorial_succ, Nat.mul_comm (n+1+1)]; exact Nat.mul_le_mul ih (by omega)

lemma jumpSeries_bounds {u : ℝ} (hu : 0 < u) :
    jump u ≤ jumpSeries u ∧ jumpSeries u ≤ (7/32) * Real.exp ((7/64)*u) := by
  let b : ℝ := 7/32
  let h := (NormedSpace.expSeries_div_hasSum_exp ((7/64:ℝ)*u)).mul_left b
  rw [← Real.exp_eq_exp_ℝ] at h
  have hb (n : ℕ) : ‖jumpPower n u / (n+1).factorial‖ ≤ b * (((7/64:ℝ)*u)^n/n.factorial) := by
    have hp := jumpPower_bounds n hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hp.1 (by positivity))]
    calc _ ≤ (b^(n+1)*u^n/n.factorial)/(2:ℝ)^n := div_le_div₀ (by dsimp [b]; positivity) hp.2 (by positivity) (by exact_mod_cast factorial_ge_two_pow n)
         _ = _ := by
           change (b^(n+1)*u^n/n.factorial)/(2:ℝ)^n = _
           rw [show (7/64:ℝ)*u = b*u/2 by dsimp [b]; ring, div_pow (b*u), mul_pow b, pow_succ b]; ring
  have hs := h.summable.of_norm_bounded hb
  have hlo := hs.le_tsum 0 (fun n _ => div_nonneg (jumpPower_bounds n hu).1 (by positivity))
  refine ⟨by simpa [jumpPower,jumpSeries] using hlo, ?_⟩
  exact (hs.tsum_le_tsum (fun n => (le_abs_self _).trans (hb n)) h.summable).trans_eq h.tsum_eq

end Fujii.FifthOrder
