import Fujii.WeightedHistory.PrimePowers
import Fujii.HigherPowers
import Fujii.IntegratedShift

/-! Bounds for both terms below the central scale. The prime majorant for the
higher powers includes an extra `log p` compared with the unweighted race. -/
noncomputable section
open Complex Set Filter
namespace Fujii.WeightedHistory
open private primeMajor degreeRatio majorize_powers degree_summable norm_tsum_majorant from Fujii.HigherPowers
open private near_lines_box from Fujii.IntegratedShift

lemma left_bound (hRH : RH4) : ∃ C ≥ (0:ℝ), ∀ y : ℝ,
    ‖VerticalIntegral' (shiftedIntegrand 1 2 0 y) (1/4)‖ ≤ C * Real.exp ((1/4)*y) := by
  obtain ⟨C,hC,h⟩ := near_lines_box (a₁:=1) (r₁:=2) hRH one_pos (by norm_num : (0:ℝ)<2)
  exact ⟨C,hC, h 1 ⟨le_rfl,le_rfl⟩ 2 ⟨le_rfl,le_rfl⟩ (σ:=1/4) (u:=0)
    ⟨le_rfl,by norm_num⟩ le_rfl (by norm_num)⟩

/-- The undivided higher-degree terms are negligible against `exp(y/2)`. -/
theorem higher_bound : ∃ C ≥ (0:ℝ), ∀ y : ℝ, ‖higher y‖ ≤ C * Real.exp ((2/5)*y) := by
  let B := lineMass 1 2 (2/5)
  have hB : 0 ≤ B := by dsimp [B,lineMass]; positivity
  let P (p : Nat.Primes) := Real.log p.val * primeMajor p
  have hP : Summable P := summable_log_powers (by norm_num : (1:ℝ)<6/5)
  have hP₀ (p : Nat.Primes) : 0 ≤ P p := mul_nonneg (Real.log_nonneg (by exact_mod_cast p.prop.one_le)) (by dsimp [primeMajor]; positivity)
  have hD : 0 ≤ ∑' j : ℕ, degreeRatio^j := tsum_nonneg fun j ↦ pow_nonneg (by dsimp [degreeRatio]; positivity) j
  let C := B * (∑' p, P p) * ∑' j : ℕ, degreeRatio^j
  refine ⟨C,mul_nonneg (mul_nonneg hB (tsum_nonneg hP₀)) hD,?_⟩; intro y
  let A := B * Real.exp ((2/5)*y)
  have hA : 0 ≤ A := mul_nonneg hB (Real.exp_pos _).le
  have ht (p : Nat.Primes) (j : ℕ) : ‖dampedMangoldtTerm 1 2 y (p.val^(j+3)) 0‖ ≤ A*degreeRatio^j*P p := by
    have hp : 0 < (p.val : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hl := Real.log_nonneg (by exact_mod_cast p.prop.one_le : 1 ≤ (p.val:ℝ))
    have hx := div_pos (pow_pos hp (j+3)) (Real.exp_pos y)
    have hK := norm_inverseKernel_le (a:=1) (r:=2) one_pos (by norm_num) hx (by norm_num : (0:ℝ)<2/5)
    rw [Real.div_rpow (pow_pos hp _).le (Real.exp_pos _).le,Real.rpow_neg (x:=Real.exp y) (Real.exp_pos y).le,
      div_inv_eq_mul,← Real.exp_mul, mul_comm y (2/5:ℝ)] at hK
    have hK' : ‖inverseKernel 1 2 ((p.val:ℝ)^(j+3)/Real.exp y)‖ ≤ A*(primeMajor p*degreeRatio^j) :=
      (hK.trans_eq (by dsimp [A,B]; ring)).trans (mul_le_mul_of_nonneg_left (majorize_powers p j) hA)
    rw [powerTerm p (by omega : 0 < j+3), norm_mul, norm_mul, norm_pow, norm_real, norm_real,
      Real.norm_eq_abs (primeCoeff _), Real.norm_of_nonneg hl]
    have hc := pow_le_one₀ (n:=j+3) (abs_nonneg _) (abs_primeCoeff_le p.val)
    calc
      _ ≤ Real.log p.val * ‖inverseKernel 1 2 ((p.val:ℝ)^(j+3)/Real.exp y)‖ := by
        gcongr; exact mul_le_of_le_one_left hl hc
      _ ≤ _ := (mul_le_mul_of_nonneg_left hK' hl).trans_eq (by dsimp [P]; ring)
  have hinner (j : ℕ) : ‖∑' p : Nat.Primes, dampedMangoldtTerm 1 2 y (p.val^(j+3)) 0‖ ≤
      (A*(∑' p, P p))*degreeRatio^j := by
    refine (norm_tsum_majorant (hP.mul_left (A*degreeRatio^j)) (fun p ↦ ht p j)).trans_eq ?_
    rw [tsum_mul_left]; ring
  refine (norm_tsum_majorant (degree_summable.mul_left (A*(∑' p, P p))) hinner).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [C,A]; ring

end Fujii.WeightedHistory
