import Fujii.SharpnessBetaEulerFinite

/-! Evaluation budgets for the Hardy brackets and the top edge, with finite rounding errors. -/
noncomputable section
open Finset
namespace Fujii.SharpnessBetaEuler

/-- Signed terms use the real logarithm of their positive odd base. -/
theorem term_eq_exp (s : ℂ) (n : ℕ) : term s n = (-1 : ℂ)^n *
    Complex.exp (-s * (Real.log (1+2*(n:ℝ)) : ℂ)) := by
  have hx : 0 < 1+2*(n:ℝ) := by positivity
  rw [term, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, mul_comm (-s)]

private theorem norm_box_at {s : ℂ} {T : ℝ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2) (ht : |s.im| ≤ T) :
    ‖s‖ ≤ T+2 ∧ ‖s+1‖ ≤ T+3 := by
  have h := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at h
  have h' := norm_add_le s 1
  rw [norm_one] at h'
  constructor <;> linarith

/-- 6074 signed odd powers suffice for absolute error `2⁻³⁷¹²` below height 250. -/
theorem norm_sub_flatApprox_high_bracket {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2)
    (ht : |s.im| ≤ 250) : ‖chi4.LFunction s - flatApprox s 4218 1856‖ ≤ radius 3712 := by
  have hs : 0 < s.re := by linarith
  obtain ⟨hn, hn'⟩ := norm_box_at hl hr ht
  rw [← approx_eq_flatApprox _ _ hs]
  apply norm_sub_approx_dyadic _ _ 2 0 _ hs
  · norm_num only [Nat.cast_ofNat, Nat.reducePow]; linarith
  · norm_num only [pow_zero, one_mul, Nat.cast_ofNat]; linarith
  · decide

/-- 1674 signed odd powers suffice for absolute error `2⁻²⁶⁹` up to height 1127. -/
theorem norm_sub_flatApprox_low_bracket {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2)
    (ht : |s.im| ≤ 1127) : ‖chi4.LFunction s - flatApprox s 1402 272‖ ≤ radius 269 := by
  have hs : 0 < s.re := by linarith
  obtain ⟨hn, hn'⟩ := norm_box_at hl hr ht
  rw [← approx_eq_flatApprox _ _ hs]
  apply norm_sub_approx_dyadic _ _ 1 3 _ hs
  · norm_num only [Nat.cast_ofNat, pow_one]; linarith
  · norm_num only [Nat.cast_ofNat]; linarith
  · decide

/-- 1418 signed odd powers suffice for absolute error `2⁻¹⁴¹` on the top edge. -/
theorem norm_sub_flatApprox_top {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2)
    (ht : |s.im| ≤ 1127) : ‖chi4.LFunction s - flatApprox s 1274 144‖ ≤ radius 141 := by
  have hs : 0 < s.re := by linarith
  obtain ⟨hn, hn'⟩ := norm_box_at hl hr ht
  rw [← approx_eq_flatApprox _ _ hs]
  apply norm_sub_approx_dyadic _ _ 1 3 _ hs
  · norm_num only [Nat.cast_ofNat, pow_one]; linarith
  · norm_num only [Nat.cast_ofNat]; linarith
  · decide

private theorem norm_sum_range_le (n : ℕ) (f : ℕ → ℂ) {e : ℝ}
    (h : ∀ k < n, ‖f k‖ ≤ e) : ‖∑ k ∈ range n, f k‖ ≤ (n:ℝ)*e := by
  calc
    _ ≤ ∑ k ∈ range n, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range n, e := sum_le_sum fun k hk ↦ h k (mem_range.mp hk)
    _ = _ := by simp

/-- Per-term complex disks of radius `e` contribute at most `(M+J)*e` to the flat sum. -/
theorem norm_flatSum_sub_le (M J : ℕ) {f g : ℕ → ℂ} {e : ℝ}
    (h : ∀ n < M+J, ‖f n - g n‖ ≤ e) :
    ‖flatSum M J f - flatSum M J g‖ ≤ ((M+J:ℕ):ℝ)*e := by
  have hh := norm_sum_range_le M (fun n ↦ f n - g n) (e:=e) (fun n hn ↦ h n (by omega))
  have ht := norm_sum_range_le J (fun k ↦ (tailWeight J k : ℂ) * (f (M+k) - g (M+k))) (e:=e) (by
    intro k hk
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tailWeight_mem J k).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (tailWeight_mem J k).2).trans (h (M+k) (by omega)))
  unfold flatSum
  rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (norm_add_le _ _).trans ((add_le_add hh ht).trans_eq (by rw [Nat.cast_add, add_mul]))

/-- Combine the analytic truncation and the disks for a finite table of signed powers. -/
theorem beta_enclosure_of_terms (M J : ℕ) (s : ℂ) (v : ℕ → ℂ) {R e : ℝ}
    (hR : ‖chi4.LFunction s - flatApprox s M J‖ ≤ R)
    (hv : ∀ n < M+J, ‖term s n - v n‖ ≤ e) :
    ‖chi4.LFunction s - flatSum M J v‖ ≤ R + ((M+J:ℕ):ℝ)*e := by
  simpa only [dist_eq_norm] using (dist_triangle (chi4.LFunction s) (flatApprox s M J) (flatSum M J v)).trans
    (show dist (chi4.LFunction s) (flatApprox s M J) + dist (flatApprox s M J) (flatSum M J v) ≤ _ by
      simp only [dist_eq_norm]; exact add_le_add hR (norm_flatSum_sub_le M J hv))

end Fujii.SharpnessBetaEuler
