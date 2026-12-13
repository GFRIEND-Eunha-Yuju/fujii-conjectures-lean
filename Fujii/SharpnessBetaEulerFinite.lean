import Fujii.SharpnessBetaEuler
import Mathlib.Data.Nat.Choose.Sum

/-! Flat dyadic weights for the Euler truncation. Each signed odd power occurs once. -/
noncomputable section
open Finset
namespace Fujii.SharpnessBetaEuler

/-- Exact numerator of the coefficient of the `k`th signed power after the prefix. -/
def tailNumerator (J k : ℕ) : ℕ :=
  ∑ l ∈ range (J+1), if k < l then J.choose l else 0

/-- Dyadic coefficient on the signed power of the odd base `2*(M+k)+1`. -/
def tailWeight (J k : ℕ) : ℝ := (tailNumerator J k : ℝ) / (2:ℝ)^J

theorem tailNumerator_le (J k : ℕ) : tailNumerator J k ≤ 2^J := by
  rw [← Nat.sum_range_choose J]
  exact sum_le_sum fun l _ ↦ by split_ifs <;> omega

@[simp] theorem tailNumerator_self (J : ℕ) : tailNumerator J J = 0 := by
  apply sum_eq_zero
  intro l hl
  simp [show ¬ J < l by have := mem_range.mp hl; omega]

/-- Backwards cumulative summation of a single Pascal row gives all the weights. -/
theorem tailNumerator_step {J k : ℕ} (hk : k < J) :
    tailNumerator J k = tailNumerator J (k+1) + J.choose (k+1) := by
  have h (l : ℕ) : (if k < l then J.choose l else 0) =
      (if k+1 < l then J.choose l else 0) + (if k+1 = l then J.choose l else 0) := by
    split_ifs <;> omega
  simp only [tailNumerator, h, sum_add_distrib, sum_ite_eq, mem_range, Nat.succ_lt_succ hk,
    ite_true]

theorem tailWeight_mem (J k : ℕ) : tailWeight J k ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · unfold tailWeight; positivity
  · unfold tailWeight
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^J)).mpr
    rw [one_mul]
    exact_mod_cast tailNumerator_le J k

/-- Linear functional for evaluating any table of signed terms at the `M+J` indices. -/
def flatSum (M J : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ range M, f n) + ∑ k ∈ range J, (tailWeight J k : ℂ) * f (M+k)

/-- Finite approximation involving exactly the odd bases up to `2*(M+J)-1`. -/
def flatApprox (s : ℂ) (M J : ℕ) : ℂ := flatSum M J (term s)

private def average (J : ℕ) (f : ℕ → ℂ) (M : ℕ) : ℂ :=
  (∑ l ∈ range (J+1), (J.choose l : ℂ) * f (M+l)) / (2:ℂ)^J

private theorem average_succ (J : ℕ) (f : ℕ → ℂ) (M : ℕ) :
    average (J+1) f M = (average J f M + average J f (M+1))/2 := by
  have h := sum_choose_succ_mul (R:=ℂ) (fun l _ ↦ f (M+l)) J
  have shift : (∑ l ∈ range (J+1), (J.choose l : ℂ) * f (M+(l+1))) =
      ∑ l ∈ range (J+1), (J.choose l : ℂ) * f ((M+1)+l) := by
    refine sum_congr rfl fun l _ ↦ ?_
    rw [show M+(l+1) = (M+1)+l by omega]
  unfold average
  rw [h, shift, pow_succ, div_mul_eq_div_div, add_div]

private theorem beta_eq_average_add_tail (J M : ℕ) {s : ℂ} (hs : 0 < s.re) :
    chi4.LFunction s = average J (partialSum s) M + (-1:ℂ)^M * tail J s (2*(M:ℝ)) := by
  induction J generalizing M with
  | zero => simpa [average] using prefix_add_tail M hs
  | succ J ih =>
    have h := congrArg₂ (· + ·) (ih M) (ih (M+1))
    simp only [pow_succ, Nat.cast_succ, show 2*((M:ℝ)+1) = 2*M+2 by ring] at h
    rw [average_succ, tail_succ J hs (by positivity : 0 ≤ 2*(M:ℝ))]
    calc
      _ = (chi4.LFunction s + chi4.LFunction s)/2 := by ring
      _ = _ := by rw [h]; ring

private theorem sum_cut {l J : ℕ} (hl : l ≤ J) (f : ℕ → ℂ) :
    (∑ k ∈ range l, f k) = ∑ k ∈ range J, if k < l then f k else 0 := by
  rw [← sum_filter]
  congr 1
  ext k; simp only [mem_range, mem_filter]; omega

private theorem average_eq_flat (M J : ℕ) (f : ℕ → ℂ) :
    average J (fun n ↦ ∑ k ∈ range n, f k) M = flatSum M J f := by
  have hchoose : (∑ l ∈ range (J+1), (J.choose l : ℂ)) = (2:ℂ)^J := by
    exact_mod_cast Nat.sum_range_choose J
  have hsplit (l : ℕ) (hl : l ∈ range (J+1)) : (∑ k ∈ range (M+l), f k) =
      (∑ k ∈ range M, f k) + ∑ k ∈ range J, if k < l then f (M+k) else 0 := by
    rw [sum_range_add, sum_cut (Nat.le_of_lt_succ (mem_range.mp hl))]
  have ht (k : ℕ) : (∑ l ∈ range (J+1), (J.choose l : ℂ) * (if k < l then f (M+k) else 0)) =
      (tailNumerator J k : ℂ) * f (M+k) := by
    simp only [tailNumerator, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero,
      sum_mul, ite_mul, mul_ite, zero_mul, mul_zero]
  unfold average flatSum
  simp_rw [sum_congr rfl (fun l hl ↦ congrArg ((J.choose l : ℂ) * ·) (hsplit l hl)),
    mul_add, sum_add_distrib, ← sum_mul, hchoose, mul_sum]
  rw [sum_comm (s := range (J+1)) (t := range J)]
  simp_rw [ht]
  rw [add_div, ← mul_sum, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num)), sum_div]
  congr 1
  apply sum_congr rfl
  intro k _
  simp only [tailWeight, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_natCast]; ring

/-- The recursive Euler approximation equals its flat, positive-weight evaluation. -/
theorem approx_eq_flatApprox (M J : ℕ) {s : ℂ} (hs : 0 < s.re) :
    approx s M J = flatApprox s M J := by
  have h := add_right_cancel ((beta_eq_approx_add_tail M J hs).symm.trans (beta_eq_average_add_tail J M hs))
  exact h.trans (average_eq_flat M J (term s))

/-- The actual beta function is a finite dyadically weighted sum plus one Abel integral. -/
theorem beta_eq_flatApprox_add_tail (M J : ℕ) {s : ℂ} (hs : 0 < s.re) :
    chi4.LFunction s = flatApprox s M J + (-1:ℂ)^M * tail J s (2*(M:ℝ)) := by
  rw [← approx_eq_flatApprox M J hs]; exact beta_eq_approx_add_tail M J hs

theorem norm_sub_flatApprox_le (M J : ℕ) {s : ℂ} (hs : 0 < s.re) {B : ℝ}
    (hB : ‖s+1‖ + J ≤ B) :
    ‖chi4.LFunction s - flatApprox s M J‖ ≤
      ‖s‖ / (s.re + J) * (1 + 2*(M:ℝ))^(-s.re) * (B / (1 + 2*(M:ℝ)))^J := by
  rw [← approx_eq_flatApprox M J hs]; exact norm_sub_approx_le M J hs hB

theorem norm_sub_flatApprox_high {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2) (ht : |s.im| ≤ 1127) :
    ‖chi4.LFunction s - flatApprox s 6144 1856‖ ≤ radius 3712 := by
  rw [← approx_eq_flatApprox _ _ (by linarith : 0 < s.re)]; exact norm_sub_approx_high hl hr ht

theorem norm_sub_flatApprox_low {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2) (ht : |s.im| ≤ 1127) :
    ‖chi4.LFunction s - flatApprox s 2048 272‖ ≤ radius 269 := by
  rw [← approx_eq_flatApprox _ _ (by linarith : 0 < s.re)]; exact norm_sub_approx_low hl hr ht

end Fujii.SharpnessBetaEuler
