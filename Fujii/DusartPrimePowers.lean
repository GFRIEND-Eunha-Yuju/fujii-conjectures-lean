import Fujii.DusartBound

/-! # An explicit prime-power correction for the Dusart bound

Write `x = 2^17 * v^4` with `v ≥ 1`. The powers with exponents two through
eight contribute at most `464 * log 4 * v^2`. Each remaining exponent gives
a root at most `4 * v`, and there are at most `log x / log 2` such exponents.
The inequality `log v ≤ v - 1` controls this count and both logarithms in
the final normalization on the entire half-line.
-/

noncomputable section

namespace Fujii.DusartBound

open Real
open Fujii.EffectiveSquares (DusartLower599)

private lemma root_le_scaled {v A : ℝ} {n m : ℕ} (hv : 1 ≤ v) (hA : 0 ≤ A) (hn : 0 < n)
    (hbase : (131072 : ℝ) ≤ A ^ n) (hdeg : 4 ≤ m * n) :
    (131072 * v ^ 4) ^ (1 / (n : ℝ)) ≤ A * v ^ m := by
  have hv0 : 0 ≤ v := by linarith
  rw [one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hn),
    rpow_natCast, mul_pow, ← pow_mul]
  exact mul_le_mul hbase (pow_le_pow_right₀ hv hdeg) (by positivity) (by positivity)

private lemma log_four_eq : log (4 : ℝ) = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num

private lemma scaled_log_le {x v : ℝ} (hv : 1 ≤ v) (hx : x = 131072 * v ^ 4) :
    log x ≤ (59 / 5 : ℝ) * v := by
  have hvp : 0 < v := by linarith
  have hlog : log (131072 : ℝ) = 17 * log 2 := by
    rw [show (131072 : ℝ) = 2 ^ 17 by norm_num, log_pow]; norm_num
  rw [hx, log_mul (by norm_num) (pow_ne_zero _ hvp.ne'), hlog, log_pow]
  norm_num
  linarith only [log_le_sub_one_of_pos hvp, log_two_lt_d9, hv]

private lemma sum_from_head (f : ℕ → ℝ) {k N : ℕ} (hk : k ≤ N) :
    ∑ i ∈ Finset.Icc k N, f i = f k + ∑ i ∈ Finset.Icc (k+1) N, f i := by
  rw [← Finset.insert_Icc_add_one_left_eq_Icc hk, Finset.sum_insert (by simp)]

private lemma scaled_primePower_bound {x v : ℝ} (hlarge : 131072 ≤ x)
    (hv : 1 ≤ v) (hx : x = 131072 * v ^ 4) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 744 * v ^ 2 := by
  let N := ⌊log x / log 2⌋₊
  let f := fun k : ℕ => Chebyshev.theta (x ^ (1 / (k : ℝ)))
  have hx0 : 0 ≤ x := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hl2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have hL := log_nonneg (show 1 ≤ x by linarith)
  have hl4 := log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have hN : 8 ≤ N := by
    apply Nat.le_floor
    rw [le_div_iff₀ hl2]
    have h := Real.le_log_of_pow_le (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ)^8 ≤ x by linarith only [hlarge])
    exact h
  have hsmall (n : ℕ) (A : ℝ) (hn : 2 ≤ n) (hA : 0 ≤ A) (hbase : (131072:ℝ) ≤ A^n) :
      f n ≤ log 4 * (A * v ^ 2) := by
    apply (Chebyshev.theta_le_log4_mul_x (rpow_nonneg hx0 _)).trans
    apply mul_le_mul_of_nonneg_left _ hl4
    rw [hx]
    exact root_le_scaled hv hA (by omega) hbase (by omega)
  have h9 : x ^ (1 / 9 : ℝ) ≤ 4 * v := by
    rw [hx]
    simpa using root_le_scaled (n := 9) (m := 1) hv (by norm_num : (0:ℝ) ≤ 4)
      (by decide) (by norm_num) (by decide)
  have htail : ∑ k ∈ Finset.Icc 9 N, f k ≤ 8 * log x * v := calc
    _ ≤ ∑ _k ∈ Finset.Icc 9 N, log 4 * (4 * v) := by
      apply Finset.sum_le_sum
      intro k hk
      apply (Chebyshev.theta_le_log4_mul_x (rpow_nonneg hx0 _)).trans
      apply mul_le_mul_of_nonneg_left _ hl4
      apply le_trans _ h9
      apply rpow_le_rpow_of_exponent_le (by linarith)
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    _ = ((Finset.Icc 9 N).card : ℝ) * (log 4 * (4 * v)) := by simp
    _ ≤ (log x / log 2) * (log 4 * (4 * v)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hc : (Finset.Icc 9 N).card ≤ N := by rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (div_nonneg hL hl2.le))
    _ = _ := by rw [log_four_eq]; field_simp; ring
  have hsum : Chebyshev.psi x - Chebyshev.theta x = ∑ k ∈ Finset.Icc 2 N, f k := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta (show 2 ≤ x by linarith), add_sub_cancel_left]
  rw [hsum, sum_from_head f (show 2 ≤ N by omega), sum_from_head f (show 3 ≤ N by omega),
    sum_from_head f (show 4 ≤ N by omega), sum_from_head f (show 5 ≤ N by omega),
    sum_from_head f (show 6 ≤ N by omega), sum_from_head f (show 7 ≤ N by omega),
    sum_from_head f hN]
  have h4 : log (4:ℝ) ≤ 7 / 5 := by rw [log_four_eq]; linarith only [log_two_lt_d9]
  calc _ ≤ 464 * log 4 * v^2 + 8 * log x * v := by
         linarith only [htail, hsmall 2 363 (by decide) (by norm_num) (by norm_num),
           hsmall 3 51 (by decide) (by norm_num) (by norm_num),
           hsmall 4 20 (by decide) (by norm_num) (by norm_num),
           hsmall 5 11 (by decide) (by norm_num) (by norm_num),
           hsmall 6 8 (by decide) (by norm_num) (by norm_num),
           hsmall 7 6 (by decide) (by norm_num) (by norm_num),
           hsmall 8 5 (by decide) (by norm_num) (by norm_num)]
       _ ≤ 464 * (7/5) * v^2 + 8 * ((59/5)*v) * v := by gcongr; exact scaled_log_le hv hx
       _ = _ := by ring

/-- An unconditional one-sided bound on the contribution of all proper prime powers,
valid for every real argument from `2^17` onward. -/
theorem psi_sub_theta_le_four_fifths {x : ℝ} (hx : 131072 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (4/5 : ℝ) * (x / (log x)^2) := by
  have hr : 1 ≤ x / 131072 := (le_div_iff₀ (by norm_num)).2 (by linarith)
  let v := (x / 131072) ^ ((4:ℝ)⁻¹)
  have hv : 1 ≤ v := one_le_rpow hr (by norm_num)
  have hv0 : 0 ≤ v := by linarith
  have hxv : x = 131072 * v^4 := by
    have h := rpow_inv_natCast_pow (n := 4) (show 0 ≤ x / 131072 by linarith) (by decide)
    change v^4 = x / 131072 at h
    rw [h]; ring
  have hl := log_pos (show 1 < x by linarith)
  have hs := scaled_primePower_bound hx hv hxv
  have hlog := scaled_log_le hv hxv
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hl)]
  calc _ ≤ (744 * v^2) * (((59/5)*v)^2) :=
         mul_le_mul hs (pow_le_pow_left₀ hl.le hlog _) (sq_nonneg _) (by positivity)
       _ ≤ (4/5:ℝ) * (131072 * v^4) := by nlinarith only [pow_nonneg hv0 4]
       _ = _ := by rw [hxv]

/-- Combining the prime-power correction with one explicit lower bound on `ψ` gives
Dusart's inequality on the entire real half-line starting at 599. -/
theorem dusartLower599_of_psi_lower
    (hψ : ∀ x : ℝ, 131671 ≤ x → x - Chebyshev.psi x ≤ x / (log x)^2) : DusartLower599 := by
  apply dusartLower599_of_theta_lower
  intro x hx
  linarith only [hψ x hx, psi_sub_theta_le_four_fifths (show 131072 ≤ x by linarith)]

end Fujii.DusartBound
