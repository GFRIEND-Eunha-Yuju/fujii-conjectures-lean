import Fujii.Basic

/-! Rational polynomial enclosures used at scale four in Theorem 3.3. -/
noncomputable section
open Finset Set Filter MeasureTheory
open scoped Topology
namespace Fujii.FifthOrder

/-- `T_m` in the paper, including its term of degree `m`. -/
def taylor (m : ℕ) (z : ℝ) : ℝ := ∑ k ∈ range (m+1), (-z)^k / k.factorial

def weight (x : ℝ) : ℝ := x^2 * Real.exp (-(x^5 / 5))

private lemma taylor_step (n : ℕ) (z : ℝ) :
    taylor (n+1) z = taylor n z + (-z)^(n+1) / (n+1).factorial := by
  simp [taylor, sum_range_succ]

private lemma taylor_deriv (n : ℕ) (z : ℝ) :
    HasDerivAt (taylor (n+1)) (-taylor n z) z := by
  have term (k : ℕ) : HasDerivAt (fun x : ℝ => (-x)^(k+1) / (k+1).factorial)
      (-((-z)^k / k.factorial)) z := by
    convert (((hasDerivAt_id z).neg.pow (k+1)).div_const ((k+1).factorial : ℝ)) using 1
    · rfl
    change -( (-z)^k / k.factorial) = ((k+1 : ℕ) : ℝ) * (-z)^(k+1-1) * (-1) / (k+1).factorial
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  induction n with
  | zero =>
    convert (hasDerivAt_const z (1:ℝ)).add (term 0) using 1
    · funext x; norm_num [taylor, sum_range_succ]
    · simp [taylor]
  | succ n ih =>
    convert ih.add (term (n+1)) using 1
    · funext x; rw [taylor_step]; rfl
    · rw [taylor_step]; ring

private lemma signed_remainder (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (-1:ℝ)^m * (taylor m z - Real.exp (-z)) := by
  induction m generalizing z with
  | zero => simpa [taylor] using (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz))
  | succ m ih =>
    let f := fun x : ℝ => (-1:ℝ)^(m+1) * (taylor (m+1) x - Real.exp (-x))
    have hd (x : ℝ) : HasDerivAt f ((-1:ℝ)^m * (taylor m x - Real.exp (-x))) x := by
      convert ((taylor_deriv m x).sub ((hasDerivAt_id x).neg.exp)).const_mul ((-1:ℝ)^(m+1)) using 1
      · rfl
      change _ = (-1:ℝ)^(m+1) * (-taylor m x - Real.exp (-x) * (-1)); rw [pow_succ]; ring
    have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x).deriv.symm ▸ ih (interior_subset hx : x ∈ Ici (0:ℝ)))
    have h := hmono (Set.self_mem_Ici : (0:ℝ) ∈ Set.Ici 0) hz hz
    simpa [f, taylor, sum_range_succ', Nat.factorial_zero] using h

lemma exp_le_taylor_even (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Real.exp (-z) ≤ taylor (2*m) z := by simpa [pow_mul] using signed_remainder (2*m) hz

lemma taylor_odd_le_exp (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    taylor (2*m+1) z ≤ Real.exp (-z) := by simpa [pow_succ, pow_mul] using signed_remainder (2*m+1) hz

/-- Signed contribution from the three odd primes below eleven. -/
theorem weight_gap : 197/1000 < weight (5/4) - weight (3/4) - weight (7/4) := by
  have a := taylor_odd_le_exp 2 (z := (5/4)^5/5) (by norm_num)
  have b := exp_le_taylor_even 1 (z := (3/4)^5/5) (by norm_num)
  have c := exp_le_taylor_even 7 (z := (7/4)^5/5) (by norm_num)
  norm_num [taylor, sum_range_succ, Nat.factorial] at a b c
  unfold weight; norm_num; linarith

lemma exp_seven_fourths_lt : Real.exp (-((7/4)^5 / 5)) < 38/1000 := by
  refine (exp_le_taylor_even 7 (by norm_num)).trans_lt ?_
  norm_num [taylor, sum_range_succ, Nat.factorial]

/-- Integrate the Taylor envelope using exact monomial antiderivatives. -/
lemma moment_polynomial (j m : ℕ) (a b : ℝ) :
    (∫ x in a..b, x^j * taylor m (x^5/5)) =
      ∑ k ∈ range (m+1), ((-1:ℝ)^k / (5^k * k.factorial)) *
        ((b^(j+5*k+1) - a^(j+5*k+1)) / (j+5*k+1 : ℕ)) := by
  have h (x : ℝ) : x^j * taylor m (x^5/5) = ∑ k ∈ range (m+1),
      ((-1:ℝ)^k / (5^k * k.factorial)) * x^(j+5*k) := by
    simp only [taylor, mul_sum]; apply sum_congr rfl; intro k _
    rw [show -(x^5/5) = (-1) * (x^5/5) by ring, mul_pow, div_pow, pow_add, pow_mul]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (f := fun k x => ((-1:ℝ)^k / (5^k * k.factorial)) * x^(j+5*k)) (fun k _ => (continuous_const.mul (continuous_pow (j+5*k))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow, Nat.cast_add_one]

private lemma moment_upper (j m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, x^j * Real.exp (-(x^5/5))) ≤ ∫ x in a..b, x^j * taylor (2*m) (x^5/5) := by
  apply intervalIntegral.integral_mono_on hab
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; unfold taylor; fun_prop
  · intro x hx; have hx' := ha.trans hx.1
    exact mul_le_mul_of_nonneg_left (exp_le_taylor_even _ (by positivity)) (pow_nonneg hx' _)

private lemma phase_deriv (x : ℝ) : HasDerivAt (fun t : ℝ => -(t^5/5)) (-(x^4)) x := by
  have h := (((hasDerivAt_pow 5 x).div_const 5).neg)
  simpa! only [Pi.neg_def, Nat.cast_ofNat, Nat.reduceSub, mul_div_cancel_left₀ _ (by norm_num : (5:ℝ) ≠ 0)] using h

/-- Negative quintic phase on the right-hand tail, integrated by its derivative. -/
lemma fourth_moment {a : ℝ} :
    IntegrableOn (fun x : ℝ => x^4 * Real.exp (-(x^5/5))) (Ioi a) ∧
    (∫ x in Ioi a, x^4 * Real.exp (-(x^5/5))) = Real.exp (-(a^5/5)) := by
  let f := fun x : ℝ => -Real.exp (-(x^5/5))
  have hd (x : ℝ) : HasDerivAt f (x^4 * Real.exp (-(x^5/5))) x := by
    simpa! only [f, Pi.neg_def, neg_mul, mul_neg, neg_neg, mul_comm] using (phase_deriv x).exp.neg
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (α := ℝ) (by decide : 5 ≠ 0)).atTop_div_const (by norm_num : (0:ℝ)<5)
    simpa [f, Function.comp_def] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).neg
  have hp (x : ℝ) (_ : x ∈ Ioi a) : 0 ≤ x^4 * Real.exp (-(x^5/5)) := by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) hp ht, ?_⟩
  simpa [f] using integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x) hp ht

private lemma moment_tail (j k : ℕ) (hjk : j+k=4) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x^j * Real.exp (-(x^5/5))) (Ioi a) ∧
    (∫ x in Ioi a, x^j * Real.exp (-(x^5/5))) ≤ Real.exp (-(a^5/5)) / a^k := by
  have h (x : ℝ) (hx : x ∈ Ioi a) : x^j * Real.exp (-(x^5/5)) ≤ (x^4 * Real.exp (-(x^5/5))) / a^k := by
    rw [le_div_iff₀ (pow_pos ha _)]; rw [show x^4 = x^j*x^k by rw [← pow_add, hjk]]
    have hp := pow_le_pow_left₀ ha.le hx.le k
    have hx0 := ha.trans hx
    calc _ = (x^j * Real.exp (-(x^5/5))) * a^k := rfl
         _ ≤ (x^j * Real.exp (-(x^5/5))) * x^k := mul_le_mul_of_nonneg_left hp (by positivity)
         _ = _ := by ring
  have maj := (fourth_moment (a := a)).1.div_const (a^k)
  have hint : IntegrableOn (fun x : ℝ => x^j * Real.exp (-(x^5/5))) (Ioi a) := by
    apply maj.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hx' := ha.trans hx
    simpa [Real.norm_eq_abs, abs_of_pos hx'] using h x hx
  refine ⟨hint, ?_⟩
  calc _ ≤ ∫ x in Ioi a, (x^4 * Real.exp (-(x^5/5))) / a^k := integral_mono_ae hint maj
          ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono h)
       _ = _ := by rw [integral_div, fourth_moment.2]

lemma moment_integrable (j : ℕ) (hj : j ≤ 4) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x^j * Real.exp (-(x^5/5))) (Ioi a) :=
  (moment_tail j (4-j) (by omega) ha).1

private lemma moment_certificate (j k : ℕ) (hjk : j+k=4) :
    (∫ x in Ioi (3/4:ℝ), x^j * Real.exp (-(x^5/5))) ≤
    (∫ x in (3/4:ℝ)..7/4, x^j * taylor 10 (x^5/5)) + (38/1000)/(7/4)^k := by
  have ht := (moment_tail j k hjk (by norm_num : (0:ℝ)<7/4)).2
  have hu := moment_upper j 5 (by norm_num : (0:ℝ)≤3/4) (by norm_num : (3/4:ℝ)≤7/4)
  rw [← intervalIntegral.integral_interval_add_Ioi (moment_integrable j (by omega) (by norm_num : (0:ℝ)<3/4))
    (moment_integrable j (by omega) (by norm_num : (0:ℝ)<7/4))]
  exact add_le_add hu (ht.trans (div_le_div_of_nonneg_right exp_seven_fourths_lt.le (by positivity)))

theorem first_moment_lt : (∫ x in Ioi (3/4:ℝ), x^1 * Real.exp (-(x^5/5))) < 569/1000 := by
  refine (moment_certificate 1 3 rfl).trans_lt ?_
  rw [moment_polynomial]; norm_num [sum_range_succ, Nat.factorial]

theorem second_moment_lt : (∫ x in Ioi (3/4:ℝ), x^2 * Real.exp (-(x^5/5))) < 647/1000 := by
  refine (moment_certificate 2 2 rfl).trans_lt ?_
  rw [moment_polynomial]; norm_num [sum_range_succ, Nat.factorial]

theorem first_moment_segment_gt : 17/100 < ∫ x in (5/4:ℝ)..7/4, x * Real.exp (-(x^5/5)) := by
  calc (17/100:ℝ) < ∫ x in (5/4:ℝ)..7/4, x^1 * taylor 9 (x^5/5) := by
         rw [moment_polynomial]; norm_num [sum_range_succ, Nat.factorial]
       _ ≤ _ := by
         apply intervalIntegral.integral_mono_on (by norm_num)
         · apply Continuous.intervalIntegrable; unfold taylor; fun_prop
         · apply Continuous.intervalIntegrable; fun_prop
         intro x hx; have hx' : 0 ≤ x := by linarith [hx.1]
         simpa using mul_le_mul_of_nonneg_left (taylor_odd_le_exp 4 (z:=x^5/5) (by positivity)) hx'

end Fujii.FifthOrder
