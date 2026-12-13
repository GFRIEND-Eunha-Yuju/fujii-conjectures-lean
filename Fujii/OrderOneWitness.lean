import Fujii.Derivatives

/-! A direct witness for the order-one case of the complete-monotonicity
criterion in Theorem 2.3, independent of any zero-location hypothesis. -/
noncomputable section
open Finset
namespace Fujii

private def amplitude (n : ℕ) : ℝ := (n : ℝ) * (4 / 5 : ℝ) ^ n

private lemma amplitude_nonneg (n : ℕ) : 0 ≤ amplitude n := by
  unfold amplitude
  positivity

private lemma amplitude_step (n : ℕ) (hn : 7 ≤ n) :
    amplitude (n+1) ≤ amplitude n * (32/35) := by
  have h : ((n:ℝ) + 1) * (4/5) ≤ n * (32/35) := by
    have : (7:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simpa [amplitude, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_right h (show 0 ≤ (4/5:ℝ)^n by positivity)

private lemma amplitude_tail (k : ℕ) : amplitude (k+7) ≤ amplitude 7 * (32/35)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      amplitude (k+1+7) = amplitude (k+7+1) := by congr 1
      _ ≤ amplitude (k+7) * (32/35) := amplitude_step _ (by omega)
      _ ≤ (amplitude 7 * (32/35)^k) * (32/35) := by gcongr
      _ = _ := by rw [pow_succ, mul_assoc]

private lemma witnessTerm (n : ℕ) :
    derivTerm 16 n (16 * Real.log (5/4)) = -primeCoeff n * amplitude n ^ 16 := by
  have he : Real.exp (-(16 * Real.log (5/4)) * (n:ℝ)) = ((4/5:ℝ)^n)^16 := by
    have ht : -(16 * Real.log (5/4)) * (n:ℝ) = ((16:ℕ):ℝ) * ((n:ℝ) * (-Real.log (5/4))) := by push_cast; ring
    rw [ht, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<5/4)]
    norm_num
  rw [derivTerm, he, amplitude, mul_pow]
  ring

/-- The derivative of even order 16 is strictly negative at a positive, explicit input. -/
theorem orderOne_deriv16_neg : iteratedDeriv 16 orderOne (16 * Real.log (5/4)) < 0 := by
  have hx : 0 < (16:ℝ) * Real.log (5/4) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  let f : ℕ → ℝ := fun n => -primeCoeff n * amplitude n ^ 16
  have heq : (fun n => derivTerm 16 n (16 * Real.log (5/4))) = f := funext witnessTerm
  have hf : Summable f := heq ▸ derivTerm_summable 16 hx
  let b : ℝ := (32/35 : ℝ)^16
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hb' : b < 1 := by norm_num [b]
  have bound (k : ℕ) : f (k+7) ≤ amplitude 7 ^ 16 * b ^ k := by
    have hc : -primeCoeff (k+7) ≤ 1 := (le_abs_self _).trans (by simpa using abs_primeCoeff_le (k+7))
    have hp := pow_le_pow_left₀ (amplitude_nonneg _) (amplitude_tail k) 16
    calc
      f (k+7) ≤ 1 * amplitude (k+7) ^ 16 := mul_le_mul_of_nonneg_right hc (pow_nonneg (amplitude_nonneg _) _)
      _ ≤ (amplitude 7 * (32/35)^k)^16 := by simpa only [one_mul] using hp
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm k 16, pow_mul]
  have tail := Summable.tsum_le_tsum bound ((summable_nat_add_iff 7).mpr hf)
    ((summable_geometric_of_lt_one hb hb').mul_left (amplitude 7 ^ 16))
  rw [tsum_mul_left, tsum_geometric_of_lt_one hb hb'] at tail
  rw [iteratedDeriv_orderOne 16 hx, heq, ← hf.sum_add_tsum_nat_add 7]
  refine lt_of_le_of_lt (add_le_add_right tail _) ?_
  norm_num [f, sum_range_succ, primeCoeff, ZMod.χ₄_nat_eq_if_mod_four, amplitude, b, Nat.reduceMod]

/-- The order-one clause of Theorem 2.3, with the observable written as in the paper. -/
theorem orderOne_not_completelyMonotone : ¬ CompletelyMonotone (fun x => -expRace 1 (1/x)) := by
  intro h
  have hfun : (fun x => -expRace 1 (1/x)) = orderOne := funext fun x => (orderOne_eq x).symm
  rw [hfun] at h
  have hx : 0 < (16:ℝ) * Real.log (5/4) := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hpos := h.2 16 _ hx
  norm_num at hpos
  exact (not_lt_of_ge hpos) orderOne_deriv16_neg

end Fujii
