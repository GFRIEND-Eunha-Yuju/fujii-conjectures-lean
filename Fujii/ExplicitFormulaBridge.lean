import Fujii.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.PrimeCounting
import Target2.Hypotheses
import Vendor.GoldbachLean.LeanLab.PNTPort.BVMax.PrimesUncond

/-! Two inputs to Lemma 3.1 of *On the Fujii conjectures*. The classical prime number
estimate is for all primes and a continuous logarithmic integral based at two. The
mod-four critical-line implications are separate from that estimate. The external
imports are from the same-pin sx349 checkout specified in the independent audit. -/
noncomputable section

namespace Fujii.ExplicitFormulaBridge

open Filter MeasureTheory Asymptotics
open LeanLab.PNTPort.BVMax (piAP piN liD liN pi_sub_liD)

/-- Specialization of the all-character open-strip hypothesis in sx349. -/
theorem rh4_of_target2 (h : Target2.GRH) : Fujii.RH4 :=
  fun s hl hr hz => h 4 Fujii.chi4 s hz hl hr

private theorem chi4_at_three : Fujii.chi4 ((3 : ℤ) : ZMod 4) = -1 := by
  change ((ZMod.χ₄ ((3 : ℤ) : ZMod 4) : ℤ) : ℂ) = -1
  rw [ZMod.χ₄_int_three_mod_four (by decide : (3 : ℤ) % 4 = 3)]
  norm_num

/-- Reduction to level two would identify the units `3` and `1`. -/
theorem chi4_isPrimitive : Fujii.chi4.IsPrimitive := by
  have htwo : ¬Fujii.chi4.FactorsThrough 2 := by
    rintro ⟨hd, ψ, hχ⟩
    have hc : IsCoprime (3 : ℤ) (4 : ℤ) := ⟨-1, 1, by norm_num⟩
    have h3 : Fujii.chi4 ((3 : ℤ) : ZMod 4) = 1 := calc
      _ = (DirichletCharacter.changeLevel hd ψ) ((3 : ℤ) : ZMod 4) := by rw [hχ]
      _ = ψ ((3 : ℤ) : ZMod 2) := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hc
      _ = 1 := by rw [show ((3 : ℤ) : ZMod 2) = 1 by decide, map_one]
    exact (by norm_num : (-1 : ℂ) ≠ 1) (chi4_at_three.symm.trans h3)
  change Fujii.chi4.conductor = 4
  by_contra hne
  have proper : ∀ d : ℕ, d ∣ 4 → d ≠ 4 → d ∣ 2 := by
    intro d hd h
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases d <;> norm_num at *
  exact htwo (DirichletCharacter.FactorsThrough.mono Fujii.chi4 Fujii.chi4.factorsThrough_conductor
    (proper _ Fujii.chi4.conductor_dvd_level hne) (by decide))

/-- The primitive-character field of the Our-Proof class suffices on its own. -/
theorem rh4_of_primitive_line
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) : Fujii.RH4 :=
  h 4 Fujii.chi4 chi4_isPrimitive

/-- Nonprincipality and the ordinary boundary nonvanishing cover `re s = 1`, which
is outside the open-strip hypothesis. -/
theorem chi4_nonzero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : Fujii.chi4.LFunction s ≠ 0 := by
  have hχ : Fujii.chi4 ≠ 1 := by
    intro heq
    have h1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
    have h4 : Fujii.chi4.conductor = 4 := chi4_isPrimitive
    omega
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re Fujii.chi4 (Or.inl hχ) hs

/-- The absolutely convergent series on the starting line evaluates the logarithmic
 derivative of the very same continued `LFunction` as in `Fujii.RH4`. -/
theorem chi4_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => Fujii.chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) s ∧
      LSeries (fun n : ℕ => Fujii.chi4 (n : ZMod 4) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
        -(deriv Fujii.chi4.LFunction s) / Fujii.chi4.LFunction s := by
  refine ⟨Fujii.chi4.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  rw [Fujii.chi4.deriv_LFunction_eq_deriv_LSeries hs, Fujii.chi4.LFunction_eq_LSeries hs]
  exact Fujii.chi4.LSeries_twist_vonMangoldt_eq hs

/-- Normalization of `Li` on the range of partial summation. -/
def liFromTwo (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- Modulus one counts every prime up to the inclusive natural floor. -/
theorem piAP_one_eq_primeCounting (x : ℝ) : piAP x 1 1 = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  classical
  unfold piAP piN
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 2
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE, Nat.mod_one, true_and]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hle, hp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.one_le, hle⟩, hp⟩

private theorem invLog_antitone (z : ℝ) :
    AntitoneOn (fun t : ℝ => 1 / Real.log t) (Set.Icc 2 z) := by
  intro s hs t _ hst
  have hs1 : 1 < s := lt_of_lt_of_le one_lt_two hs.1
  exact one_div_le_one_div_of_le (Real.log_pos hs1) (Real.log_le_log (by linarith) hst)

private theorem liFromTwo_mono {x z : ℝ} (hx : 2 ≤ x) (hxz : x ≤ z) :
    liFromTwo x ≤ liFromTwo z := by
  apply intervalIntegral.integral_mono_interval le_rfl hx hxz
  · apply (ae_restrict_mem measurableSet_Ioc).mono
    intro t ht
    exact one_div_nonneg.mpr (Real.log_nonneg (le_trans one_le_two ht.1.le))
  · apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le (hx.trans hxz)]
    exact invLog_antitone _

private theorem liN_eq_Ico {N : ℕ} (hN : 2 ≤ N) :
    liN N = ∑ i ∈ Finset.Ico 2 (N + 1), 1 / Real.log (i : ℝ) := by
  have hset : Finset.Icc 1 N = insert 1 (Finset.Ico 2 (N + 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [liN, hset, Finset.sum_insert (by simp)]
  norm_num

/-- The integral-test error is bounded even between consecutive integers. -/
theorem liD_sub_liFromTwo_bounds {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ liD x - liFromTwo x ∧ liD x - liFromTwo x ≤ 1 / Real.log 2 := by
  let N := ⌊x⌋₊
  let f := fun t : ℝ => 1 / Real.log t
  have hN : 2 ≤ N := Nat.le_floor (by simpa using hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxS : x ≤ ((N + 1 : ℕ) : ℝ) := by simpa [N] using (Nat.lt_floor_add_one x).le
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hS : 2 ≤ N + 1 := by omega
  have lower := AntitoneOn.integral_le_sum_Ico (f := f) hS (by simpa [f] using invLog_antitone (N+1))
  have upper := AntitoneOn.sum_le_integral_Ico (f := f) hN (by simpa [f] using invLog_antitone N)
  have hsum : liD x = ∑ i ∈ Finset.Ico 2 (N + 1), f i := liN_eq_Ico hN
  have hshift := Finset.sum_Ico_add' (fun i : ℕ => f i) 2 N 1
  have hsplit : liD x = f 2 + ∑ i ∈ Finset.Ico 2 N, f ↑(i + 1) := by
    rw [hsum, hshift, Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < N+1)]
    simp [add_comm]
  have hlow : liFromTwo x ≤ liD x := le_trans (liFromTwo_mono hx hxS) (by
    rw [hsum]; simpa [liFromTwo, f] using lower)
  have hupp : liD x ≤ f 2 + liFromTwo x := by
    rw [hsplit]
    apply add_le_add le_rfl
    exact le_trans (by simpa [liFromTwo, f] using upper) (liFromTwo_mono h2N hNx)
  exact ⟨sub_nonneg.mpr hlow, sub_le_iff_le_add.mpr hupp⟩

private theorem eventually_logPower_le_sqrt (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ B ≤ Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop B (by norm_num : 0 < (1/2 : ℝ))).bound one_pos
  filter_upwards [h, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hl := Real.log_pos (lt_of_lt_of_le one_lt_two hx2)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hl B),
    ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg x), one_mul] using hx

/-- The unconditional ordinary PNT remainder used for the prime squares in Lemma 3.1. -/
theorem primeCounting_sub_liFromTwo_isBigO :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - liFromTwo x)
      =O[atTop] (fun x : ℝ => x / (Real.log x)^4) := by
  obtain ⟨B, _, K, hK⟩ := pi_sub_liD 4 (by norm_num)
  refine Asymptotics.isBigO_iff.mpr ⟨K + 1 / Real.log 2, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_logPower_le_sqrt B,
    eventually_logPower_le_sqrt 4] with x hx hB h4
  have hl := Real.log_pos (lt_of_lt_of_le one_lt_two hx)
  have hQ : 1 ≤ Real.sqrt x / Real.log x ^ B := (one_le_div (Real.rpow_pos_of_pos hl B)).mpr hB
  have hp := hK x hx hQ x (by linarith) le_rfl
  rw [piAP_one_eq_primeCounting] at hp
  norm_cast at hp h4
  have hscale : 1 ≤ x / Real.log x ^ (4 : ℕ) :=
    (one_le_div (pow_pos hl 4)).mpr (h4.trans (by
      nlinarith only [Real.sq_sqrt (show 0 ≤ x by linarith), sq_nonneg (Real.sqrt x - 1), hx]))
  obtain ⟨hd0, hd⟩ := liD_sub_liFromTwo_bounds hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x / Real.log x ^ (4 : ℕ))]
  calc
    _ ≤ |(Nat.primeCounting ⌊x⌋₊ : ℝ) - liD x| + |liD x - liFromTwo x| := abs_sub_le _ _ _
    _ ≤ K * x / Real.log x ^ (4 : ℕ) + 1 / Real.log 2 :=
      add_le_add hp (by rwa [abs_of_nonneg hd0])
    _ ≤ K * (x / Real.log x ^ (4 : ℕ)) + (1 / Real.log 2) * (x / Real.log x ^ (4 : ℕ)) := by
      rw [mul_div_assoc]
      apply add_le_add le_rfl
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (one_div_nonneg.mpr (Real.log_pos one_lt_two).le)
    _ = _ := by rw [add_mul]

end Fujii.ExplicitFormulaBridge
