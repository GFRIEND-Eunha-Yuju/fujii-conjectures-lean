import Fujii.PrimePowerInversion
import Fujii.BetaZeroMassRounding

/-! Explicit bounds for the von Mangoldt part of the five real Hadamard rows.
At exponent five, keep the terms at 3, 5 and 7 and telescope the tail from 9.
Increasing the exponent by `k` saves at least `3⁻ᵏ` on each nonzero term. -/
noncomputable section
open Filter
namespace Fujii

private def fifthTerm (s n : ℕ) := ‖LSeries.term signedMangoldt (s : ℂ) n‖

private lemma fifthTerm_eq (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fifthTerm s n = ‖signedMangoldt n‖ / (n : ℝ)^s := by
  simp only [fifthTerm, LSeries.norm_term_eq, ite_eq_right hn, Complex.natCast_re, Real.rpow_natCast]

private lemma fifthTerm_le_log (s : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fifthTerm s n ≤ Real.log n / (n : ℝ)^s := by
  rw [fifthTerm_eq s hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  rw [signedMangoldt, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
  exact (mul_le_of_le_one_left hΛ (chi4.norm_le_one _)).trans ArithmeticFunction.vonMangoldt_le_log

private lemma fifthTerm_character_zero (s n : ℕ) (he : ZMod.χ₄ (n : ZMod 4) = 0) :
    fifthTerm s n = 0 := by
  have h : chi4 (n : ZMod 4) = 0 := by change ((ZMod.χ₄ _ : ℤ) : ℂ) = 0; rw [he]; norm_num
  simp [fifthTerm, LSeries.term, signedMangoldt, h]

private lemma fifthTerm_small (s : ℕ) {n : ℕ} (hn : n ≤ 2) : fifthTerm s n = 0 := by
  interval_cases n
  · simp [fifthTerm]
  · simp [fifthTerm, signedMangoldt, ArithmeticFunction.vonMangoldt_apply_one]
  · exact fifthTerm_character_zero s 2 (by decide)

private lemma fifthTerm_summable (s : ℕ) (hs : 1 < s) : Summable (fifthTerm s) := by
  have h : Summable (LSeries.term signedMangoldt (s : ℂ)) :=
    (ExplicitFormulaBridge.chi4_vonMangoldt (s := (s : ℂ)) (by exact_mod_cast hs)).1
  exact h.norm

private lemma fifthTerm_prefix : ∑ n ∈ Finset.range 9, fifthTerm 5 n ≤
    1.1/3^5 + 2/5^5 + 2/7^5 := by
  have h3 : Real.log 3 < 1.1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval (native := false) [prec := 24]
  have h5 : Real.log 5 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval (native := false) [prec := 24]
  have h7 : Real.log 7 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; dyadic_interval (native := false) [prec := 24]
  have hsum : ∑ n ∈ Finset.range 9, fifthTerm 5 n = fifthTerm 5 3 + fifthTerm 5 5 + fifthTerm 5 7 := by
    norm_num [Finset.sum_range_succ, fifthTerm_small 5 (n := 0) (by decide),
      fifthTerm_small 5 (n := 1) (by decide), fifthTerm_small 5 (n := 2) (by decide),
      fifthTerm_character_zero 5 4 (by decide), fifthTerm_character_zero 5 6 (by decide),
      fifthTerm_character_zero 5 8 (by decide)]
  rw [hsum]
  have t3 := fifthTerm_le_log 5 (n := 3) (by decide)
  have t5 := fifthTerm_le_log 5 (n := 5) (by decide)
  have t7 := fifthTerm_le_log 5 (n := 7) (by decide)
  norm_num at t3 t5 t7 ⊢
  linarith only [h3,h5,h7,t3,t5,t7]

private lemma fifthTerm_tail_step (j : ℕ) : fifthTerm 5 (j+9) ≤
    1/(6*((j : ℝ)+8)^3) - 1/(6*((j : ℝ)+9)^3) := by
  let x : ℝ := (j : ℝ)+8
  have hx : 0 < x := by dsimp [x]; positivity
  have hxp : 0 < x+1 := by positivity
  have hxj : ((j+9 : ℕ) : ℝ) = x+1 := by simp [x]; ring
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (x+1)/2 by positivity)
  rw [Real.log_div hxp.ne' (by norm_num)] at hlog
  have hhalf : Real.log (x+1) ≤ (x+1)/2 := by linarith only [hlog,Real.log_two_lt_d9]
  have h := fifthTerm_le_log 5 (n := j+9) (by omega)
  rw [hxj] at h
  have hs : 1/(2*(x+1)^4) ≤ 1/(6*x^3) - 1/(6*(x+1)^3) := by
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hx9 : (j : ℝ)+9 = x+1 := by dsimp [x]; ring
  rw [hx9]
  apply h.trans
  apply (div_le_div_of_nonneg_right hhalf (by positivity)).trans
  calc ((x+1)/2) / (x+1)^5 = 1/(2*(x+1)^4) := by field_simp
       _ ≤ _ := hs

private lemma fifthTerm_tail : (∑' j : ℕ, fifthTerm 5 (j+9)) ≤ 1/(6*8^3) := by
  have hsum := (fifthTerm_summable 5 (by decide)).comp_injective (add_left_injective 9)
  apply le_of_tendsto' hsum.tendsto_sum_tsum_nat
  intro N
  have partialBound (m : ℕ) : ∑ j ∈ Finset.range m, fifthTerm 5 (j+9) ≤
      1/(6*8^3) - 1/(6*((m : ℝ)+8)^3) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, show (m : ℝ)+1+8 = (m : ℝ)+9 by ring]
      linarith only [ih, fifthTerm_tail_step m]
  exact (partialBound N).trans (sub_le_self _ (by positivity))

private lemma fifthTerm_mass_lt : (∑' n, fifthTerm 5 n) < 0.0057 := by
  rw [← (fifthTerm_summable 5 (by decide)).sum_add_tsum_nat_add 9]
  linarith only [fifthTerm_prefix, fifthTerm_tail]

private lemma fifthTerm_decay (k n : ℕ) : fifthTerm (5+k) n ≤ fifthTerm 5 n / 3^k := by
  by_cases h : n ≤ 2
  · rw [fifthTerm_small _ h, fifthTerm_small _ h, zero_div]
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  rw [fifthTerm_eq _ (by omega), fifthTerm_eq _ (by omega), pow_add, ← div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by norm_num) h3 k)

/-- Absolute numerical bound for the actual beta logarithmic derivative on all
integer arguments `5+k`. -/
theorem beta_logDeriv_fifth_right_lt (k : ℕ) :
    ‖logDeriv chi4.LFunction ((5+k : ℕ) : ℂ)‖ < 0.0057/(3 : ℝ)^k := by
  let s := 5+k
  have hs : 1 < s := by dsimp [s]; omega
  obtain ⟨h,hval⟩ := ExplicitFormulaBridge.chi4_vonMangoldt (s := (s : ℂ)) (by exact_mod_cast hs)
  change Summable (LSeries.term signedMangoldt (s : ℂ)) at h
  have he : (∑' n, LSeries.term signedMangoldt (s : ℂ) n) = -logDeriv chi4.LFunction (s : ℂ) := by
    change LSeries signedMangoldt (s : ℂ) = _ at hval
    simpa only [LSeries,logDeriv_apply,neg_div] using hval
  calc ‖logDeriv chi4.LFunction (s : ℂ)‖ = ‖∑' n, LSeries.term signedMangoldt (s : ℂ) n‖ := by
         rw [he,norm_neg]
       _ ≤ ∑' n, fifthTerm s n := norm_tsum_le_tsum_norm h.norm
       _ ≤ (∑' n, fifthTerm 5 n) / 3^k := by
         rw [div_eq_mul_inv, ← tsum_mul_right]
         exact (fifthTerm_summable s hs).tsum_le_tsum
           (fun n ↦ by simpa only [div_eq_mul_inv] using fifthTerm_decay k n)
           ((fifthTerm_summable 5 (by decide)).mul_right _)
       _ < _ := div_lt_div_of_pos_right fifthTerm_mass_lt (by positivity)

end Fujii
