import Fujii.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The small-scale quantitative bound in the proof of Lemma 2.1, p. 8.
Pair through 37, then dominate the full integer tail starting at 41. -/
noncomputable section
open Finset
namespace Fujii

private theorem scaled_gap {a X : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (hX' : X ≤ 29) (k : ℕ) :
    4 + (k:ℝ) / 4 ≤ (((k:ℝ)+41)/X)^a - (19/X)^a := by
  let z : ℝ := ((k:ℝ)+12)/29
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hB := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ z) (by linarith : 1 ≤ a)
  have hA : 10*z ≤ a*z := mul_le_mul_of_nonneg_right ha hz
  have hS : (19/29 : ℝ)^a ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
  have hfactor : 1 ≤ (29/X)^a := Real.one_le_rpow ((le_div_iff₀ hX).mpr (by linarith)) (by linarith)
  have hlow : 4 + (k:ℝ)/4 ≤ (1+z)^a - (19/29:ℝ)^a := by
    dsimp [z] at hB hA ⊢
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hdiff : 0 ≤ (1+z)^a - (19/29:ℝ)^a := le_trans (by positivity) hlow
  have h1 : ((k:ℝ)+41)/X = (1+z)*(29/X) := by dsimp [z]; ring
  have h2 : (19:ℝ)/X = (19/29)*(29/X) := by ring
  rw [h1, h2, Real.mul_rpow (by linarith : 0 ≤ 1+z) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 19/29) (by positivity), ← sub_mul]
  exact hlow.trans (le_mul_of_one_le_right hdiff hfactor)

private lemma exp_neg_four_bound : Real.exp (-4) ≤ (1:ℝ)/16 := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 4
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg]
  simpa only [one_div] using (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16) hp)

private theorem tail_weight {a X : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (hX' : X ≤ 29) (k : ℕ) :
    expKernel a ((k+41:ℕ)/X) ≤ expKernel a (19/X) / 16 * (4/5:ℝ)^k := by
  have he : Real.exp (-(1/4 : ℝ)) ≤ 4/5 := by
    rw [Real.exp_neg]
    have h : (5/4 : ℝ) ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4:ℝ)]
    convert (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5/4) h) using 1 <;> norm_num [one_div]
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le he k
  unfold expKernel
  push_cast
  calc
    _ ≤ Real.exp (-((19 / X)^a) + -4 + ((k:ℝ) * -(1/4))) :=
      Real.exp_le_exp.mpr (by linarith [scaled_gap ha hX hX' k])
    _ = Real.exp (-((19/X)^a)) * Real.exp (-4) * Real.exp (-(1/4))^k := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by
      have hc := mul_le_mul_of_nonneg_left exp_neg_four_bound (Real.exp_pos (-((19/X)^a))).le
      have hd : Real.exp (-((19/X)^a)) * (1 / 16) = Real.exp (-((19/X)^a)) / 16 := by ring
      rw [hd] at hc
      exact mul_le_mul hc hp (pow_nonneg (Real.exp_pos _).le _) (by positivity)

private theorem weight_antitone {a X : ℝ} (ha : 0 ≤ a) (hX : 0 < X)
    {m n : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n) : expKernel a (n/X) ≤ expKernel a (m/X) :=
  Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow (div_nonneg hm hX.le) (by gcongr) ha))

/-- The small-scale slice of Lemma 2.1, including its strict quantitative margin. -/
theorem expRace_small_scale {a X : ℝ} (ha : 10 ≤ a) (hX : 0 < X) (hX' : X ≤ 29) :
    expRace a X < -(1/2:ℝ) * Real.exp (-((19/X)^a)) := by
  let w : ℕ → ℝ := fun n => expKernel a (n/X)
  let f : ℕ → ℝ := fun n => primeCoeff n * w n
  let major : ℕ → ℝ := fun k => w 19 / 16 * (4/5:ℝ)^k
  have hw (n : ℕ) : 0 < w n := Real.exp_pos _
  have hm : Summable major := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num)).mul_left _
  have hb (k : ℕ) : ‖f (k+41)‖ ≤ major k := by
    have hk : w (k+41) ≤ major k := tail_weight ha hX hX' k
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw _)]
    exact (mul_le_of_le_one_left (hw _).le (abs_primeCoeff_le _)).trans hk
  have ht := hm.of_norm_bounded hb
  have hf : Summable f := (summable_nat_add_iff 41).mp ht
  have htail := ht.tsum_le_tsum (fun k => (le_abs_self _).trans (hb k)) hm
  have hval : ∑' k, major k = w 19 * (5/16) := by
    dsimp only [major]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  rw [hval] at htail
  have monot (m n : ℕ) (hmn : m ≤ n) : w n ≤ w m :=
    weight_antitone (by linarith : 0 ≤ a) hX (Nat.cast_nonneg _) (by exact_mod_cast hmn)
  have hhead : ∑ n ∈ range 41, f n ≤ - w 19 := by
    norm_num [f, sum_range_succ, primeCoeff, ZMod.χ₄_nat_eq_if_mod_four, Nat.reduceMod]
    linarith [monot 3 5 (by decide), monot 7 13 (by decide), monot 11 17 (by decide),
      monot 23 29 (by decide), monot 31 37 (by decide)]
  change ∑' n, f n < -(1/2:ℝ) * w 19
  rw [← hf.sum_add_tsum_nat_add 41]
  linarith [hw 19]

end Fujii
