import Fujii.SharpnessBetaEulerTail

/-! Finite Euler summation for the actual Dirichlet beta function in `0 < re s`. -/
noncomputable section
open Finset
namespace Fujii.SharpnessBetaEuler

/-- The `n`th signed odd power in the beta Dirichlet series, indexed from zero. -/
def term (s : ℂ) (n : ℕ) : ℂ := (-1 : ℂ)^n * ((1 + 2*(n:ℝ) : ℝ):ℂ)^(-s)

/-- Ordinary truncation at `M` odd powers, starting with the power of 1. -/
def partialSum (s : ℂ) (M : ℕ) : ℂ := ∑ n ∈ range M, term s n

/-- Ordinary prefix plus the first `J` terms of Euler's normalized difference expansion. -/
def approx (s : ℂ) (M J : ℕ) : ℂ := partialSum s M +
  (-1 : ℂ)^M * ∑ j ∈ range J, powerDiff j s (1 + 2*(M:ℝ)) / 2

/-- Ordinary signed truncation is exact after adding the undifferenced Abel tail. -/
theorem prefix_add_tail (M : ℕ) {s : ℂ} (hs : 0 < s.re) :
    chi4.LFunction s = partialSum s M + (-1:ℂ)^M * tail 0 s (2*(M:ℝ)) := by
  induction M with
  | zero => simpa only [partialSum, range_zero, sum_empty, pow_zero, Nat.cast_zero, mul_zero,
      one_mul, zero_add] using beta_eq_tail hs
  | succ M ih =>
    have ht := tail_add_shift 0 hs (by positivity : 0 ≤ 2*(M:ℝ))
    rw [ih, partialSum, partialSum, sum_range_succ, term, Nat.cast_succ, pow_succ,
      show 2*((M:ℝ)+1) = 2*M+2 by ring]
    rw [powerDiff] at ht
    rw [← ht]; ring

private theorem tail_eq_sum (J : ℕ) {s : ℂ} (hs : 0 < s.re) {d : ℝ} (hd : 0 ≤ d) :
    tail 0 s d = (∑ j ∈ range J, powerDiff j s (1+d)/2) + tail J s d := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, add_assoc, ← tail_eq_half_add_succ J hs hd, ← ih]

/-- Exact finite formula with a signed, absolutely convergent integral remainder. -/
theorem beta_eq_approx_add_tail (M J : ℕ) {s : ℂ} (hs : 0 < s.re) :
    chi4.LFunction s = approx s M J + (-1:ℂ)^M * tail J s (2*(M:ℝ)) := by
  rw [prefix_add_tail M hs, tail_eq_sum J hs (by positivity : 0 ≤ 2*(M:ℝ)), approx]; ring

/-- Kernel-checked truncation error for arbitrary height and `0 < re s`. -/
theorem norm_sub_approx_le (M J : ℕ) {s : ℂ} (hs : 0 < s.re) {B : ℝ}
    (hB : ‖s+1‖ + J ≤ B) :
    ‖chi4.LFunction s - approx s M J‖ ≤
      ‖s‖ / (s.re + J) * (1 + 2*(M:ℝ))^(-s.re) * (B / (1 + 2*(M:ℝ)))^J := by
  rw [beta_eq_approx_add_tail M J hs, add_sub_cancel_left, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  exact norm_tail_le J hs (by positivity) hB

/-- Absolute dyadic error radius at `b` bits. -/
def radius (b : ℕ) : ℝ := (2:ℝ)⁻¹ ^ b

private lemma norm_box {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2) (ht : |s.im| ≤ 1127) :
    ‖s‖ ≤ 1129 ∧ ‖s+1‖ ≤ 1130 := by
  have hz := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hz
  have h := norm_add_le s 1
  rw [norm_one] at h
  constructor <;> linarith

private lemma coarse_bound (M J : ℕ) {s : ℂ} (hs : 0 < s.re) {B p q : ℝ}
    (hB : ‖s+1‖ + J ≤ B) (hp : ‖s‖ / (s.re+J) ≤ p) (hq : B/(1+2*(M:ℝ)) ≤ q) :
    ‖chi4.LFunction s - approx s M J‖ ≤ p * q^J := by
  have hB₀ : 0 ≤ B := (by positivity : 0 ≤ ‖s+1‖ + J).trans hB
  have hx : 1 ≤ 1+2*(M:ℝ) := by have h := Nat.cast_nonneg (α := ℝ) M; linarith
  have hden := hs.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg J))
  have hh := div_nonneg (norm_nonneg s) hden.le
  apply (norm_sub_approx_le M J hs hB).trans
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hq J) (by positivity) (hh.trans hp)
  exact (mul_le_of_le_one_right hh (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr hs.le))).trans hp

/-- A dyadic test for choosing the two truncation parameters at any height.
The error is `2^(-bits)` when `b` bits per difference pay for `loss` prefactor bits. -/
theorem norm_sub_approx_dyadic (M J b loss bits : ℕ) {s : ℂ} (hs : 0 < s.re)
    (hfreq : ‖s+1‖ + J ≤ (1+2*(M:ℝ)) / (2:ℝ)^b)
    (hpref : ‖s‖ ≤ (2:ℝ)^loss * (s.re+J)) (hbits : b*J = loss+bits) :
    ‖chi4.LFunction s - approx s M J‖ ≤ radius bits := by
  have hden : 0 < s.re + (J:ℝ) := hs.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  refine (coarse_bound M J hs (B:=‖s+1‖+J) (p:=(2:ℝ)^loss) (q:=((2:ℝ)⁻¹)^b)
    le_rfl ((div_le_iff₀ hden).mpr hpref) ?_).trans_eq ?_
  · apply (div_le_iff₀ (by positivity : 0 < 1+2*(M:ℝ))).mpr
    simpa only [inv_pow, div_eq_mul_inv, mul_comm] using hfreq
  · have hcancel : (2:ℝ)^loss * ((2:ℝ)⁻¹)^loss = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    rw [← pow_mul, hbits, pow_add, ← mul_assoc, hcancel, one_mul, radius]

/-- High-precision budget on the entire Hardy/top rectangle (8000 distinct bases). -/
theorem norm_sub_approx_high {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2) (ht : |s.im| ≤ 1127) :
    ‖chi4.LFunction s - approx s 6144 1856‖ ≤ radius 3712 := by
  obtain ⟨hn,hn'⟩ := norm_box hl hr ht
  have hs : 0 < s.re := by linarith
  refine (coarse_bound 6144 1856 hs (B:=2986) (p:=1) (q:=((2:ℝ)⁻¹)^2) ?_ ?_ ?_).trans_eq ?_
  · norm_num only [Nat.cast_ofNat]; linarith
  · apply (div_le_iff₀ (by norm_num; linarith : 0 < s.re + (1856:ℕ))).mpr
    norm_num only [Nat.cast_ofNat, one_mul]; linarith
  · norm_num
  · rw [one_mul, ← pow_mul]; rfl

/-- Smaller budget on the same rectangle (2320 distinct bases). -/
theorem norm_sub_approx_low {s : ℂ} (hl : 1/2 ≤ s.re) (hr : s.re ≤ 2) (ht : |s.im| ≤ 1127) :
    ‖chi4.LFunction s - approx s 2048 272‖ ≤ radius 269 := by
  obtain ⟨hn,hn'⟩ := norm_box hl hr ht
  have hs : 0 < s.re := by linarith
  refine (coarse_bound 2048 272 hs (B:=1402) (p:=8) (q:=(2:ℝ)⁻¹) ?_ ?_ ?_).trans_eq ?_
  · norm_num only [Nat.cast_ofNat]; linarith
  · apply (div_le_iff₀ (by norm_num; linarith : 0 < s.re + (272:ℕ))).mpr
    norm_num only [Nat.cast_ofNat]; linarith
  · norm_num
  · rw [show 272 = 3+269 by decide, pow_add, show (2:ℝ)⁻¹ ^ 3 = 1/8 by norm_num, radius, ← mul_assoc, show (8:ℝ)*(1/8) = 1 by norm_num, one_mul]

end Fujii.SharpnessBetaEuler
