import Fujii.FifthOrderTaylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Integer majorant for the prime tail at scale four. -/
noncomputable section
open Finset Set Filter MeasureTheory
namespace Fujii.FifthOrder

private lemma square_le_two_pow (m : ℕ) : (m+4)^2 ≤ 2^(m+4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show m.succ+4 = (m+4)+1 by omega, pow_succ 2]
    exact le_trans (show (m+4+1)^2 ≤ (m+4)^2*2 by nlinarith only [Nat.zero_le m, Nat.zero_le (m^2)]) (Nat.mul_le_mul_right 2 ih)

lemma quintic_majorant {n : ℕ} (hn : 11 ≤ n) :
    2*((n:ℝ)/4)^2 * Real.exp (-(((n:ℝ)/4)^5/5)) ≤ (1/8:ℝ)*(1/3:ℝ)^n := by
  have h : (11:ℝ) ≤ n := by exact_mod_cast hn
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11) h 4
  have he := Real.exp_le_exp.mpr (show -(((n:ℝ)/4)^5/5) ≤ -2*(n:ℝ) by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)^4-11^4 by linarith) (Nat.cast_nonneg (α:=ℝ) n)])
  have he₂ : Real.exp (-2) ≤ 1/6 := by
    rw [Real.exp_neg, inv_eq_one_div]; apply one_div_le_one_div_of_le (by norm_num);
    rw [show (2:ℝ)=1+1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  have hs : (n:ℝ)^2 ≤ 2^n := by
    have := square_le_two_pow (n-4)
    rw [Nat.sub_add_cancel (by omega)] at this; exact_mod_cast this
  rw [mul_comm (-2), Real.exp_nat_mul] at he
  calc _ = (1/8:ℝ)*(n:ℝ)^2 * Real.exp (-(((n:ℝ)/4)^5/5)) := by ring
       _ ≤ (1/8:ℝ)*2^n * (1/6:ℝ)^n := mul_le_mul (by gcongr) (he.trans (pow_le_pow_left₀ (Real.exp_pos _).le he₂ _)) (Real.exp_pos _).le (by positivity)
       _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

/-- An absolute bound for the contribution from index eleven onward. -/
theorem prime_tail_lt {f : ℕ → ℝ} (h : ∀ n, 11 ≤ n → |f n| ≤ 2*((n:ℝ)/4)^2 * Real.exp (-(((n:ℝ)/4)^5/5))) :
    Summable f ∧ |∑' k : ℕ, f (k+11)| < 1/100000 := by
  let A := (1/8:ℝ) * (1/3:ℝ)^11
  have H := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) < 1)).mul_left A
  have hb (k : ℕ) : ‖f (k+11)‖ ≤ A*(1/3:ℝ)^k := by
    have hh := (h (k+11) (by omega)).trans (quintic_majorant (n:=k+11) (by omega))
    simpa only [Real.norm_eq_abs, A, pow_add, mul_right_comm, mul_assoc, mul_left_comm, mul_comm] using hh
  have hs := H.of_norm_bounded hb
  refine ⟨(summable_nat_add_iff 11).mp hs, ?_⟩
  calc _ ≤ ∑' k : ℕ, ‖f (k+11)‖ := norm_tsum_le_tsum_norm hs.norm
       _ ≤ ∑' k : ℕ, A*(1/3:ℝ)^k := hs.norm.tsum_le_tsum hb H
       _ < _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num [A]

end Fujii.FifthOrder
