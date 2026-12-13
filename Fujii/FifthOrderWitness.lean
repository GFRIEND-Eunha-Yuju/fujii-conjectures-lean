import Fujii.FifthOrderKernel
import Fujii.FifthOrderBounds
import Fujii.FifthOrderTail
import Fujii.FractionalPrimePowers

/-! The independent, unconditional finite witness in Theorem 3.3 at `a = 1`, `r = 1/5`, `X = 4`. -/
noncomputable section
open Finset
namespace Fujii.FifthOrder

/-- The actual prime-race summand with its common positive normalization factored out. -/
def normalizedTerm (n : ℕ) : ℝ :=
  primeCoeff n * (weight (n/4) + correction (n/4))

lemma fractionalRace_eq_normalized_sum : fractionalRace 1 (1/5) 4 = scale * ∑' n, normalizedTerm n := by
  rw [fractionalRace, race, ← tsum_mul_left]
  apply tsum_congr; intro n
  cases n with
  | zero => norm_num [primeCoeff, normalizedTerm]
  | succ n =>
    rw [inverseKernel_eq_weight_add_correction (by positivity : 0 < ((n+1:ℕ):ℝ)/4), Complex.ofReal_re, normalizedTerm]
    ring

private lemma normalizedTerm_le {n : ℕ} (hn : 11 ≤ n) :
    |normalizedTerm n| ≤ 2*((n:ℝ)/4)^2 * Real.exp (-(((n:ℝ)/4)^5/5)) := by
  let t := (n:ℝ)/4
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ t := by dsimp only [t]; linarith
  have ht := zero_lt_one.trans_le h1
  have hw : 0 ≤ weight t := by unfold weight; positivity
  have hfrac : (7/32)/t^3 ≤ t^2 := by
    apply (div_le_iff₀ (pow_pos ht 3)).mpr
    exact (by norm_num : (7/32:ℝ) ≤ 1).trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (one_le_pow₀ h1))
  have hr : correction t ≤ t^2 * Real.exp (-(t^5/5)) :=
    (correction_le ht).trans (mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le)
  change |primeCoeff n * (weight t + correction t)| ≤ 2*t^2 * Real.exp (-(t^5/5))
  rw [abs_mul, abs_of_nonneg (add_nonneg hw (correction_nonneg ht))]
  calc _ ≤ 1 * (weight t + correction t) := mul_le_mul_of_nonneg_right (abs_primeCoeff_le n) (add_nonneg hw (correction_nonneg ht))
       _ ≤ _ := by rw [one_mul, weight]; linarith only [hr]

/-- Summability and the absolute tail bound for the signed, normalized prime terms. -/
theorem normalized_prime_tail : Summable normalizedTerm ∧ |∑' k : ℕ, normalizedTerm (k+11)| < 1/100000 :=
  prime_tail_lt fun _ hn => normalizedTerm_le hn

private lemma small_primes : ∑ n ∈ range 11, normalizedTerm n =
    (weight (5/4) + correction (5/4)) - (weight (3/4) + correction (3/4)) -
      (weight (7/4) + correction (7/4)) := by
  norm_num [normalizedTerm, sum_range_succ, primeCoeff, ZMod.χ₄_nat_eq_if_mod_four, Nat.reduceMod] <;> ring

/-- The independent positive finite witness in Theorem 3.3. -/
theorem fractionalRace_one_fifth_four_gt : (103/1000 : ℝ) < Fujii.fractionalRace 1 (1/5) 4 := by
  obtain ⟨hs, htail⟩ := normalized_prime_tail
  have hsum : (9839/100000 : ℝ) < ∑' n, normalizedTerm n := by
    rw [← hs.sum_add_tsum_nat_add 11, small_primes]
    linarith only [weight_gap, correction_three_lt, correction_five_gt, correction_seven_lt, (abs_lt.mp htail).1]
  rw [fractionalRace_eq_normalized_sum]
  calc (103/1000 : ℝ) < (21/20)*(9839/100000) := by norm_num
       _ < scale*(9839/100000) := mul_lt_mul_of_pos_right scale_gt (by norm_num)
       _ < _ := mul_lt_mul_of_pos_left hsum ((by norm_num : (0:ℝ)<21/20).trans scale_gt)

end Fujii.FifthOrder
