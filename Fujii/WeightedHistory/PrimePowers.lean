import Fujii.WeightedHistory.Mellin
import Fujii.FractionalPrimePowers

/-! At zero translation the twisted von Mangoldt coefficients carry their full
prime logarithm. There is no integration over the translation and no divisor `log n`. -/
noncomputable section
open Complex Filter Set MeasureTheory
namespace Fujii.WeightedHistory
open private primeCoeff_coe primeSquareCoeff from Fujii.FractionalPrimePowers

/-- All degrees at least three, with the undivided von Mangoldt coefficient. -/
def higher (y : ℝ) : ℂ := ∑' j : ℕ, ∑' p : Nat.Primes, dampedMangoldtTerm 1 2 y (p.val^(j+3)) 0
/-- Real odd-prime square kernel, at the same `y` as the contour. -/
def sqTerm (y : ℝ) (n : ℕ) : ℝ := if n.Prime ∧ 2 < n then integerKernel 2 ((n:ℝ)^2 / Real.exp y) else 0
/-- Degree two: a full `log p` per odd prime, not half a logarithm. -/
def squares (y : ℝ) : ℝ := ∑' n : ℕ, Real.log n * sqTerm y n

lemma powerTerm (p : Nat.Primes) {k : ℕ} (hk : 0 < k) (y : ℝ) :
    dampedMangoldtTerm 1 2 y (p.val^k) 0 = (primeCoeff p.val : ℂ)^k * (Real.log p.val : ℝ) *
      inverseKernel 1 2 ((p.val : ℝ)^k / Real.exp y) := by
  rw [dampedMangoldtTerm, signedMangoldt, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime p.prop]; simp [← primeCoeff_coe p.prop]

lemma kernel_two {x : ℝ} (hx : 0 < x) : inverseKernel 1 2 x = (integerKernel 2 x : ℂ) := by
  simpa only [Nat.cast_ofNat] using inverseKernel_one_nat_eq_integerKernel (k:=2) (by decide) hx

private lemma degree_one (y : ℝ) :
    (∑' p : Nat.Primes, dampedMangoldtTerm 1 2 y (p.val^1) 0) = (weightedSum (Real.exp (-y)) : ℂ) := by
  rw [weightedSum, Complex.ofReal_tsum]; apply tsum_congr; intro p
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [powerTerm p (by decide : 0 < 1), pow_one, pow_one,
    kernel_two (div_pos hp (Real.exp_pos y))]
  simp [coeff, Real.exp_neg, div_eq_mul_inv]

private lemma degree_two (y : ℝ) :
    (∑' p : Nat.Primes, dampedMangoldtTerm 1 2 y (p.val^2) 0) = (squares y : ℂ) := by
  rw [squares, Complex.ofReal_tsum]
  let f := fun n : ℕ ↦ ((Real.log n * sqTerm y n : ℝ) : ℂ)
  have h : Function.support f ⊆ {n : ℕ | n.Prime} := by
    intro n hn; by_contra hp; exact hn (by simp [f,sqTerm,show ¬n.Prime from hp])
  change _ = ∑' n, f n; rw [← tsum_subtype_eq_of_support_subset h]
  apply tsum_congr; intro p
  have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [powerTerm p (by decide : 0 < 2), primeSquareCoeff,
    kernel_two (div_pos (pow_pos hp 2) (Real.exp_pos y))]
  by_cases h2 : 2 < p.val <;> simp [f,sqTerm,p.prop,h2]

set_option maxHeartbeats 800000 in
/-- Unconditional inversion and separation into prime degrees. -/
theorem start_eq_prime_degrees (y : ℝ) :
    VerticalIntegral' (shiftedIntegrand 1 2 0 y) 2 =
      (weightedSum (Real.exp (-y)) : ℂ) + (squares y : ℂ) + higher y := by
  let f := fun n : ℕ ↦ dampedMangoldtTerm 1 2 y n 0
  have hs := dampedMangoldt_hasSum (a:=1) (r:=2) (u:=0) one_pos (by norm_num) le_rfl y
  have hf : Summable f := hs.summable
  have hsupport : Function.support f ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn; by_contra h
    exact hn (by simp [f,dampedMangoldtTerm,signedMangoldt,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
  let g := fun (p : Nat.Primes) (j : ℕ) ↦ f (p.val ^ (j+1))
  have hj : Summable (Function.uncurry g) := by
    change Summable (f ∘ Subtype.val ∘ Nat.Primes.prodNatEquiv)
    exact hf.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
  have hd : Summable (fun j ↦ ∑' p, g p j) := hj.prod_symm.prod
  calc
    _ = ∑' n, f n := hs.tsum_eq.symm
    _ = ∑' (p : Nat.Primes) (j : ℕ), g p j := tsum_eq_tsum_primes_of_support_subset_prime_powers hf hsupport
    _ = ∑' (j : ℕ) (p : Nat.Primes), g p j := (Summable.tsum_comm hj).symm
    _ = (∑ j ∈ Finset.range 2, ∑' p, g p j) + (∑' j, ∑' p, g p (j+2)) := (hd.sum_add_tsum_nat_add 2).symm
    _ = _ := by
      have h₁ : (∑' p, g p 0) = (weightedSum (Real.exp (-y)) : ℂ) := degree_one y
      have h₂ : (∑' p, g p 1) = (squares y : ℂ) := degree_two y
      have h₃ : (∑' j, ∑' p, g p (j+2)) = higher y := rfl
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,h₁,h₂,h₃]

/-- The explicit formula for the actual log-weighted order-two observable under RH4. -/
theorem weighted_explicit (hRH : RH4) (y : ℝ) :
    (weightedSum (Real.exp (-y)) : ℂ) = VerticalIntegral' (shiftedIntegrand 1 2 0 y) (1/4) -
      (Real.exp (y/2) : ℂ) * zeroWave 1 2 (1/2) y - (squares y : ℂ) - higher y := by
  have h := infinite_shift_crossing (a:=1) (r:=2) (u:=0) hRH one_pos (by norm_num) le_rfl (by norm_num) y
  rw [start_eq_prime_degrees, sub_zero, ← ofReal_mul, ← ofReal_exp,
    show (1/2:ℝ)*y = y/2 by ring] at h
  linear_combination h

end Fujii.WeightedHistory
