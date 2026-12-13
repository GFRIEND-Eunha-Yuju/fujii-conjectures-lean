import IntroProgress.Converse
import Fujii.ExponentialThreshold
import Fujii.IntegerConsequences

/-! # Exponential prime-race limits in the original variable

All statements keep the prime coefficient unweighted. In particular none of the
integer-order results below asserts the historical equivalence with a `log p` factor.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace Fujii.IntroProgress

/-- Literal integer character of the odd primes as a real coefficient. -/
def characterPrimeSum (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, if n.Prime ∧ 2 < n then ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * K (x * n) else 0

/-- The character in the introduction agrees on odd primes with the parity sign in Fujii’s conjectures. -/
theorem characterPrimeSum_eq_original (K : ℝ → ℝ) : characterPrimeSum K = originalPrimeSum K := by
  funext x
  unfold characterPrimeSum originalPrimeSum
  apply tsum_congr
  intro n
  by_cases hp : n.Prime ∧ 2 < n
  · have ho : n % 2 = 1 := hp.1.eq_two_or_odd.resolve_left (by omega)
    have hd : (n-1)/2 = n/2 := by omega
    simp [hp, ZMod.χ₄_eq_neg_one_pow ho, hd]
  · simp [hp]

private theorem original_limit_iff_race (K : ℝ → ℝ) :
    Tendsto (originalPrimeSum K) (𝓝[>] (0 : ℝ)) atBot ↔ Tendsto (race K) atTop atBot := by
  rw [funext (originalPrimeSum_eq_race K)]
  exact tendsto_inverseScale_iff

/-- For any *fixed* positive exponent the original limit is equivalent to both
critical-line placement and the sharp threshold inequality, including equality. -/
theorem exp_limit_iff_RH4_and_le_alphaStar {a : ℝ} (ha : 0 < a) :
    Tendsto (characterPrimeSum (expKernel a)) (𝓝[>] (0 : ℝ)) atBot ↔ RH4 ∧ a ≤ alphaStar := by
  rw [characterPrimeSum_eq_original]
  constructor
  · intro h
    have hRH := RH4_of_original_exp_limit ha h
    exact ⟨hRH, (expRace_tendsto_atBot_iff_le_alphaStar hRH ha).mp ((original_limit_iff_race _).mp h)⟩
  · rintro ⟨hRH, hle⟩
    exact (original_limit_iff_race _).mpr ((expRace_tendsto_atBot_iff_le_alphaStar hRH ha).mpr hle)

/-- No numerical catalogue premise is needed up to and including ten. -/
theorem exp_limit_iff_RH4_of_le_ten {a : ℝ} (ha : 0 < a) (ht : a ≤ 10) :
    Tendsto (characterPrimeSum (expKernel a)) (𝓝[>] (0 : ℝ)) atBot ↔ RH4 := by
  rw [exp_limit_iff_RH4_and_le_alphaStar ha]
  exact ⟨And.left, fun hRH ↦ ⟨hRH, ht.trans (alphaStar_spec hRH).1.1.le⟩⟩

/-- The unweighted original display for the exact historical Fujii range (p. 1). -/
theorem fujii_unweighted_equivalence {a : ℝ} (ha : a ∈ Ioo 0 4.19) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, if n.Prime ∧ 2 < n then
      ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * Real.exp (-((x*n)^a)) else 0)
      (𝓝[>] (0 : ℝ)) atBot ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4.LFunction s = 0 → s.re = 1/2 :=
  exp_limit_iff_RH4_of_le_ten ha.1 (ha.2.le.trans (by norm_num))

/-- The unweighted *family* of all positive integer orders is equivalent to `RH4`;
this does not extract `RH4` from an arbitrary individual integer-order limit. -/
theorem all_integer_limits_iff_RH4 :
    (∀ k : ℕ, 1 ≤ k → Tendsto (characterPrimeSum (integerKernel k)) (𝓝[>] (0 : ℝ)) atBot) ↔ RH4 := by
  constructor
  · intro h
    have h1 := h 1 le_rfl
    have heq : characterPrimeSum (integerKernel 1) = characterPrimeSum (expKernel 1) := by
      rw [characterPrimeSum_eq_original, characterPrimeSum_eq_original]
      funext x
      rw [originalPrimeSum_eq_race, originalPrimeSum_eq_race, integerRace_one]
      rfl
    rw [heq] at h1
    exact (exp_limit_iff_RH4_of_le_ten one_pos (by norm_num)).mp h1
  · intro hRH k hk
    rw [characterPrimeSum_eq_original]
    have hone := (expRace_tendsto_atBot_iff_le_alphaStar hRH one_pos).mpr
      ((by norm_num : (1 : ℝ) ≤ 10).trans (alphaStar_spec hRH).1.1.le)
    exact (original_limit_iff_race _).mpr (integerRace_tendsto_atBot_of_orderOne hone k hk)

end Fujii.IntroProgress
