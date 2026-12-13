import Fujii.Basic
import Mathlib.Topology.Algebra.Order.Field

/-! # Original prime-sum normalization and inverse scale -/
noncomputable section
open Set Filter
open scoped Topology
namespace Fujii

/-- The prime sum in the original variable, with Fujii's parity coefficient. -/
def originalPrimeSum (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime ∧ 2 < n then (-1 : ℝ) ^ ((n - 1) / 2) * K (x * n) else 0

/-- The mod-four race at scale `1/x` equals the original weighted prime sum. -/
theorem originalPrimeSum_eq_race (K : ℝ → ℝ) (x : ℝ) :
    originalPrimeSum K x = race K (1 / x) := by
  unfold originalPrimeSum race
  apply tsum_congr
  intro n
  by_cases hp : n.Prime ∧ 2 < n
  · have hodd : n % 2 = 1 := (hp.1.eq_two_or_odd.resolve_left (by omega))
    have hdiv : (n - 1) / 2 = n / 2 := by omega
    simp [hp, primeCoeff, ZMod.χ₄_eq_neg_one_pow hodd, hdiv, mul_comm]
  · simp [hp, primeCoeff]

/-- Inverting the scale identifies the two filters in Fujii's original limits. -/
theorem tendsto_inverseScale_iff {f : ℝ → ℝ} :
    Tendsto (fun x : ℝ ↦ f (1 / x)) (𝓝[>] 0) atBot ↔ Tendsto f atTop atBot := by
  constructor
  · intro h
    simpa [Function.comp_def, one_div] using h.comp tendsto_inv_atTop_nhdsGT_zero
  · intro h
    simpa [Function.comp_def, one_div] using h.comp tendsto_inv_nhdsGT_zero

end Fujii
