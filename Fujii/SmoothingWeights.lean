import Fujii.Abel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Bounds for the mass of a single integer bin and the truncated exponential tail. -/
noncomputable section
open Finset Set
namespace Fujii
open FiniteRace

def expWeight (a X : ℝ) (n : ℕ) : ℝ := expKernel a (n / X)

theorem expWeight_pos (a X : ℝ) (n : ℕ) : 0 < expWeight a X n := Real.exp_pos _

theorem expWeight_bin_nonneg {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (n : ℕ) :
    0 ≤ binMass (expWeight a X) n := by
  apply sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg _))
  apply Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hX.le) _ ha
  exact div_le_div_of_nonneg_right (by push_cast; linarith) hX.le

private theorem expKernel_derivative {a X t : ℝ} (ht : 0 < t) (hX : 0 < X) :
    HasDerivAt (fun u : ℝ => expKernel a (u/X))
      (-(a/t) * ((t/X)^a * Real.exp (-((t/X)^a)))) t := by
  have h := ((((hasDerivAt_id t).div_const X).rpow_const (p := a) (Or.inl (div_pos ht hX).ne')).neg.exp)
  convert h using 1 <;> try rfl
  dsimp
  rw [Real.rpow_sub_one (div_pos ht hX).ne']
  field_simp

/-- The derivative bound uses the maximum of `z exp(-z)` at `z = 1`.
Here `exp 1 ≥ 2` suffices because both deficit areas have exact certificates. -/
theorem expWeight_bin_le {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X) (n : ℕ) (hn : 0 < n) :
    binMass (expWeight a X) n ≤ a / (2*n) := by
  let f : ℝ → ℝ := fun t => expKernel a (t / X)
  let f' : ℝ → ℝ := fun t => -(a/t) * ((t/X)^a * Real.exp (-((t/X)^a)))
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < (n+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self n
  have hD (t : ℝ) (ht : t ∈ Icc (n:ℝ) (↑(n+1:ℕ))) : HasDerivAt f (f' t) t :=
    expKernel_derivative (lt_of_lt_of_le hn' ht.1) hX
  obtain ⟨t, hmem, hval⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => hD t (Ioo_subset_Icc_self ht))
  let z : ℝ := (t / X)^a
  have hz : 0 ≤ z := Real.rpow_nonneg (div_nonneg (hn'.trans hmem.1).le hX.le) _
  have hpeak : z * Real.exp (-z) ≤ 1/2 := by
    have h1 : z ≤ Real.exp (z-1) := by linarith [Real.add_one_le_exp (z-1)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
    rw [← Real.exp_add, show z-1 + -z = -1 by ring] at h2
    have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    exact h2.trans (by simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) he)
  have hcoef : a/t ≤ a/(n:ℝ) := div_le_div_of_nonneg_left ha hn' hmem.1.le
  have h := mul_le_mul hcoef hpeak (mul_nonneg hz (Real.exp_pos _).le) (by positivity)
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, div_one] at hval
  change -(a/t) * (z * Real.exp (-z)) = f ((n:ℝ)+1) - f n at hval
  change f n - f (↑(n+1:ℕ)) ≤ _
  push_cast
  convert (show f n - f ((n:ℝ)+1) ≤ a/n * (1/2) by linarith) using 1 <;> ring

/-- The tangent to the exponent gives a geometric majorant starting at the cut. -/
theorem expWeight_tail_le {a X C : ℝ} (ha : 1 ≤ a) (hX : 0 < X) {N : ℕ} (hN : 0 < N)
    (hslope : C * N ≤ a * ((N:ℝ)/X)^a) (k : ℕ) :
    expWeight a X (k+N) ≤ expWeight a X N * Real.exp (-C)^k := by
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  let v : ℝ := (k:ℝ)/N
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hfac : (↑(k+N) : ℝ)/X = (1+v)*((N:ℝ)/X) := by dsimp [v]; push_cast; field_simp; ring
  have hconv := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ v) ha
  have hpow : 0 ≤ ((N:ℝ)/X)^a := Real.rpow_nonneg (by positivity) _
  have hscaled := mul_le_mul_of_nonneg_right hconv hpow
  have hs := mul_le_mul_of_nonneg_right hslope hv
  have heq : C*(N:ℝ)*v = C*(k:ℝ) := by dsimp [v]; field_simp
  rw [heq] at hs
  have hgap : ((N:ℝ)/X)^a + C*(k:ℝ) ≤ (↑(k+N)/X)^a := by
    rw [hfac, Real.mul_rpow (by linarith : 0 ≤ 1+v) (by positivity)]
    linarith only [hscaled, hs]
  unfold expWeight expKernel
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hgap])

/-- A finite Abel prefix plus an explicit absolutely convergent tail. -/
theorem expRace_le_of_tail {a X r : ℝ} {N : ℕ} (hr : 0 ≤ r) (hr' : r < 1)
    (ht : ∀ k, expWeight a X (k+N) ≤ expWeight a X N * r^k) :
    expRace a X ≤ -(massBefore (expWeight a X) N + (before N : ℝ) * expWeight a X N)
      + expWeight a X N / (1-r) := by
  let f : ℕ → ℝ := fun n => primeCoeff n * expWeight a X n
  have hsum := (summable_geometric_of_lt_one hr hr').mul_left (expWeight a X N)
  have hmajor k : ‖f (k+N)‖ ≤ expWeight a X N * r^k := by
    rw [Real.norm_eq_abs, show f (k+N) = primeCoeff (k+N) * expWeight a X (k+N) from rfl,
      abs_mul, abs_of_pos (expWeight_pos ..)]
    exact (mul_le_of_le_one_left (expWeight_pos ..).le (abs_primeCoeff_le _)).trans (ht k)
  have hs := hsum.of_norm_bounded hmajor
  have hf : Summable f := (summable_nat_add_iff N).mp hs
  have htail := hs.tsum_le_tsum (fun k => (le_abs_self _).trans (hmajor k)) hsum
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr', ← div_eq_mul_inv] at htail
  change ∑' n, f n ≤ _
  rw [← hf.sum_add_tsum_nat_add N]
  exact add_le_add (abel_prefix (expWeight a X) N).le htail

end Fujii
