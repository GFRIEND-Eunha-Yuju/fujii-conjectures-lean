import Fujii.RaceMultiplierInversion
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The signed prime Dirichlet polynomial in the §4 tangency calculation

The Mellin term uses `racePrimeFourier`. At a cutoff `P`, absolute convergence and
comparison with the integral of `x^(-d)` bound the omitted odd primes uniformly in
frequency. On the quadrature strip the same comparison bounds even the sum of norms.
-/
noncomputable section
open scoped BigOperators
namespace Fujii.Tangency.PrimeFringe

private abbrev coeff (n : ℕ) : ℂ := (primeCoeff n : ℂ)
private abbrev term (d t : ℝ) : ℕ → ℂ := LSeries.term coeff (vertical d t)

/-- The Dirichlet polynomial of the signed odd primes `p ≤ P`, before the factor `X^s`. -/
def polynomial (P : ℕ) (d t : ℝ) : ℂ :=
  ∑ p ∈ (Finset.Icc 3 P).filter Nat.Prime, LSeries.term (fun n ↦ (primeCoeff n : ℂ)) (vertical d t) p

private theorem polynomial_eq_range (P : ℕ) (d t : ℝ) :
    polynomial P d t = ∑ n ∈ Finset.range (P + 1), term d t n := by
  unfold polynomial
  apply Finset.sum_subset
  · intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2)
  · intro p hp hn
    have h : ¬ (p.Prime ∧ 2 < p) := by
      rintro ⟨hprime, hgt⟩
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgt, Nat.le_of_lt_succ (Finset.mem_range.mp hp)⟩, hprime⟩)
    simp [LSeries.term, primeCoeff, h]

private theorem summable_term {d : ℝ} (hd : 1 < d) (t : ℝ) : Summable (term d t) := by
  apply LSeriesSummable_of_le_const_mul_rpow (x := 1) (by simpa only [vertical_re] using hd)
  exact ⟨1, fun n _ ↦ by simpa [coeff] using abs_primeCoeff_le n⟩

private theorem norm_term_le {n : ℕ} (hn : n ≠ 0) (d t : ℝ) :
    ‖term d t n‖ ≤ (n : ℝ) ^ (-d) := calc
  ‖term d t n‖ = |primeCoeff n| / (n : ℝ)^d := by
    simp only [term, coeff, LSeries.norm_term_eq, ite_eq_right hn, vertical_re,
      Complex.norm_real, Real.norm_eq_abs]
  _ ≤ 1 / (n : ℝ)^d := div_le_div_of_nonneg_right (abs_primeCoeff_le n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  _ = _ := by rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]

/-- Absolute tail bound, including multiplicative norm weights before any cancellation. -/
theorem tsum_norm_tail_le {P : ℕ} (hP : 0 < P) {d : ℝ} (hd : 1 < d) (t : ℝ) :
    (∑' k : ℕ, ‖LSeries.term (fun n ↦ (primeCoeff n : ℂ)) (vertical d t) (k + (P + 1))‖) ≤
      (P : ℝ) ^ (1 - d) / (d - 1) := by
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have he : -d < -1 := neg_lt_neg hd
  have anti : AntitoneOn (fun x : ℝ ↦ x^(-d)) (Set.Ici (P : ℝ)) :=
    fun x hx _ _ hxy ↦ Real.rpow_le_rpow_of_nonpos (hp.trans_le hx) hxy (by linarith)
  have hs := (summable_term hd t).norm.comp_injective (add_left_injective (P + 1))
  have hmajor := (Real.summable_nat_rpow.mpr he).comp_injective (add_left_injective (P + 1))
  calc
    _ ≤ ∑' k : ℕ, ((k + (P + 1) : ℕ) : ℝ)^(-d) :=
      hs.tsum_le_tsum (fun k ↦ norm_term_le (by omega) d t) hmajor
    _ ≤ ∫ x in Set.Ioi (P : ℝ), x^(-d) := by
      simpa only [Nat.add_assoc] using anti.tsum_comp_add_le_integral P
        (integrableOn_Ioi_rpow_of_lt he hp) (fun x hx ↦ Real.rpow_nonneg (hp.trans hx).le _)
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt he hp, show -d + 1 = 1 - d by ring,
        show 1 - d = -(d - 1) by ring, neg_div_neg_eq]

/-- Full prime `LSeries` minus the polynomial with the last allowed prime included. -/
theorem norm_sub_polynomial_le {P : ℕ} (hP : 0 < P) {d : ℝ} (hd : 1 < d) (t : ℝ) :
    ‖racePrimeFourier d t - polynomial P d t‖ ≤ (P : ℝ) ^ (1 - d) / (d - 1) := by
  rw [polynomial_eq_range]
  change ‖(∑' n, term d t n) - _‖ ≤ _
  rw [← (summable_term hd t).sum_add_tsum_nat_add (P + 1), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm ((summable_term hd t).norm.comp_injective
    (add_left_injective (P + 1)))).trans (tsum_norm_tail_le hP hd t)

/-- Prime cutoff used after moving the tail to `Re s = 16`. -/
theorem norm_prime_tail_512 (t : ℝ) :
    ‖racePrimeFourier 16 t - polynomial 512 16 t‖ ≤ (512 : ℝ)^(-15 : ℝ) / 15 := by
  simpa only [Nat.cast_ofNat, show (1 : ℝ) - 16 = -15 by norm_num,
    show (16 : ℝ) - 1 = 15 by norm_num] using
    norm_sub_polynomial_le (P := 512) (by decide) (d := 16) (by norm_num) t

/-- An absolute bound on the retained terms, uniform for all `d ≥ 2` and all cutoffs. -/
theorem sum_norm_polynomial_le_half (P : ℕ) {d : ℝ} (hd : 2 ≤ d) (t : ℝ) :
    (∑ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
      ‖LSeries.term (fun n ↦ (primeCoeff n : ℂ)) (vertical d t) p‖) ≤ 1 / 2 := by
  have hs := (summable_term (d := 2) (by norm_num) t).norm
  have hfirst : ∑ n ∈ Finset.range 3, ‖term 2 t n‖ = 0 := by
    simp [Finset.sum_range_succ, term, coeff, LSeries.term, primeCoeff]
  have hsplit := hs.sum_add_tsum_nat_add 3
  rw [hfirst, zero_add] at hsplit
  calc
    _ ≤ ∑ p ∈ (Finset.Icc 3 P).filter Nat.Prime, ‖term 2 t p‖ :=
      Finset.sum_le_sum fun p _ ↦ LSeries.norm_term_le_of_re_le_re coeff
        (by simpa only [vertical_re] using hd) p
    _ ≤ ∑' n, ‖term 2 t n‖ := hs.sum_le_tsum _ (fun n _ ↦ norm_nonneg _)
    _ = ∑' n : ℕ, ‖term 2 t (n + 3)‖ := hsplit.symm
    _ ≤ (2 : ℝ) ^ (1 - (2 : ℝ)) / (2 - 1) :=
      tsum_norm_tail_le (P := 2) (by decide) (d := 2) (by norm_num) t
    _ = 1 / 2 := by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_neg_one, div_one, one_div]

/-- The strip bound for the unscaled Dirichlet polynomial used on the Mellin mesh. -/
theorem norm_prime_polynomial_strip {d : ℝ} (hd : d ∈ Set.Icc 2 4) (t : ℝ) :
    ‖polynomial 512 d t‖ ≤ 1 :=
  (norm_sum_le _ _).trans ((sum_norm_polynomial_le_half 512 hd.1 t).trans (by norm_num))

/-- Reinserting `X^s` gives exactly the exponential sum evaluated at the mesh nodes. -/
theorem mesh_prime_sum_eq (P : ℕ) (d t : ℝ) {X : ℝ} (hX : 0 < X) :
    (∑ p ∈ (Finset.Icc 3 P).filter Nat.Prime,
      (primeCoeff p : ℂ) * Complex.exp (vertical d t * (Real.log (X / p) : ℝ))) =
      Complex.exp (vertical d t * (Real.log X : ℝ)) * polynomial P d t := by
  rw [polynomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpin := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have hpos : 0 < p := by omega
  have hreal : 0 < (p : ℝ) := Nat.cast_pos.mpr hpos
  have hcomplex : (p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [LSeries.term_of_ne_zero hpos.ne', Complex.cpow_def_of_ne_zero hcomplex,
    Real.log_div hX.ne' hreal.ne', Complex.ofReal_sub, mul_sub, Complex.exp_sub,
    show (p : ℂ) = ((p : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_log hreal.le]
  rw [mul_comm (vertical d t) ((Real.log p : ℝ) : ℂ)]
  ring

end Fujii.Tangency.PrimeFringe
