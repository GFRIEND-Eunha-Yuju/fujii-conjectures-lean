import Fujii.IntegerConvolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Consequences of the order-one inputs to Theorem 2.3 (pp. 8–9).
The logarithmic lower bound propagates divergence even when the initial finite
interval contains terms of either sign. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Fujii

/-- If `-S` is at least one beyond `T`, the next convolution grows at least
logarithmically. The explicit error bounds the contribution from `(0,T]`. -/
theorem integerRace_succ_log_lower (k : ℕ) {T X : ℝ} (hT : 0 < T) (hTX : T ≤ X)
    (htail : ∀ t ≥ T, 1 ≤ -race (integerKernel (k+1)) t) :
    Real.exp (-1) * Real.log (X / T) - (2 * ∑' n : ℕ, ((n : ℝ)^2)⁻¹) * T^2 ≤
      -race (integerKernel (k+2)) X := by
  let B : ℝ := 2 * ∑' n : ℕ, ((n : ℝ)^2)⁻¹
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (tsum_nonneg fun n => by positivity)
  have hX := hT.trans_le hTX
  have hx := one_div_pos.mpr hX
  let f := fun t : ℝ => Real.exp (-((1/X)*t)) * (-race (integerKernel (k+1)) t) / t
  have h0 : IntegrableOn f (Ioi 0) := by
    simpa only [f, integerObservable, one_div, inv_inv] using
      integerObservable_laplace_integrable k hx
  have hIT := h0.mono_set (Ioi_subset_Ioi hT.le)
  have hIX := h0.mono_set (Ioi_subset_Ioi hX.le)
  have hsmall : -(B * T^2) ≤ ∫ t in 0..T, f t := by
    rw [intervalIntegral.integral_of_le hT.le]
    calc
      _ = ∫ _ : ℝ in Ioc 0 T, -(B*T) := by
        rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hT.le, smul_eq_mul]
        ring
      _ ≤ _ := by
        apply setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioc]))
          (h0.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro t ht
        have hb : ‖race (integerKernel (k+1)) t‖ ≤ B * t^2 := by
          calc
            _ ≤ _ := integerRace_bound k ht.1
            _ = _ := by dsimp [B]; ring
        apply neg_le_of_abs_le
        change ‖f t‖ ≤ B*T
        calc
          ‖f t‖ = Real.exp (-((1/X)*t)) * ‖race (integerKernel (k+1)) t‖ / t := by
            simp [f, norm_div, norm_mul, Real.norm_of_nonneg ht.1.le,
              Real.norm_of_nonneg (Real.exp_pos _).le]
          _ ≤ 1 * (B * t^2) / t := div_le_div_of_nonneg_right (mul_le_mul
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le ht.1.le)))
            hb (norm_nonneg _) zero_le_one) ht.1.le
          _ = B * t := by field_simp [ht.1.ne']
          _ ≤ B * T := mul_le_mul_of_nonneg_left ht.2 hB
  have hmid : Real.exp (-1) * Real.log (X / T) ≤ ∫ t in T..X, f t := by
    have hinv : ContinuousOn (fun t : ℝ => 1/t) (Icc T X) :=
      continuousOn_const.div continuousOn_id fun t ht => (hT.trans_le ht.1).ne'
    rw [← integral_one_div_of_pos hT hX, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hTX, intervalIntegral.integral_of_le hTX]
    apply setIntegral_mono_on ((hinv.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
      (hIT.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro t ht
    have hweight : Real.exp (-1) ≤ Real.exp (-((1/X)*t)) := by
      apply Real.exp_le_exp.mpr (neg_le_neg _)
      rw [one_div_mul_eq_div]
      exact (div_le_one₀ hX).mpr ht.2
    simpa only [f, ← mul_div_assoc] using div_le_div_of_nonneg_right
      (mul_le_mul hweight (htail _ ht.1.le) zero_le_one (Real.exp_pos _).le) (hT.trans ht.1).le
  have hlarge : 0 ≤ ∫ t in Ioi X, f t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (htail t (hTX.trans ht.le))))
      (hX.trans ht).le
  have heq : -race (integerKernel (k+2)) X = ∫ t in Ioi 0, f t := by
    simpa only [f, integerObservable, one_div, inv_inv] using integerObservable_laplace k hx
  rw [heq, ← intervalIntegral.integral_interval_add_Ioi h0 hIT,
    ← intervalIntegral.integral_interval_add_Ioi hIT hIX]
  change Real.exp (-1) * Real.log (X / T) - B*T^2 ≤ _
  linarith only [hsmall, hmid, hlarge]

/-- Divergence at one integer order propagates using only its limit at infinity. -/
theorem integerRace_tendsto_atBot_succ (k : ℕ)
    (hlim : Tendsto (race (integerKernel (k+1))) atTop atBot) :
    Tendsto (race (integerKernel (k+2))) atTop atBot := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (tendsto_atBot.1 hlim (-1))
  let T := max 1 a
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htail (t : ℝ) (ht : T ≤ t) : 1 ≤ -race (integerKernel (k+1)) t := by
    have h := ha t ((le_max_right 1 a).trans ht)
    linarith
  have hlog : Tendsto (fun X : ℝ => Real.exp (-1) * Real.log (X/T)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.exp_pos _)
      (Real.tendsto_log_atTop.comp (Tendsto.atTop_div_const hT tendsto_id))
  apply tendsto_neg_atTop_iff.mp
  apply tendsto_atTop_mono' atTop ((eventually_ge_atTop T).mono fun X hTX =>
    integerRace_succ_log_lower k hT hTX htail)
  simpa only [sub_eq_add_neg] using
    tendsto_atTop_add_const_right atTop (-((2 * ∑' n : ℕ, ((n : ℝ)^2)⁻¹) * T^2)) hlog

/-- The `S`-form of the limit in Theorem 2.3 at every positive integer order. -/
theorem integerRace_tendsto_atBot_of_orderOne (hlim : Tendsto (expRace 1) atTop atBot)
    (k : ℕ) (hk : 1 ≤ k) : Tendsto (race (integerKernel k)) atTop atBot := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction j with
  | zero => rwa [show race (integerKernel 1) = expRace 1 from funext integerRace_one]
  | succ j ih => exact integerRace_tendsto_atBot_succ j ih

/-- Changing to the paper's inverse scale identifies the two one-sided limits. -/
theorem integerObservable_tendsto_zeroRight_iff (k : ℕ) :
    Tendsto (integerObservable k) (𝓝[>] (0 : ℝ)) atTop ↔
      Tendsto (race (integerKernel k)) atTop atBot := by
  constructor
  · intro h
    apply tendsto_neg_atTop_iff.mp
    simpa only [Function.comp_def, integerObservable, one_div, inv_inv] using
      h.comp (tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ))
  · intro h
    change Tendsto (fun x : ℝ => -race (integerKernel k) (1/x)) (𝓝[>] 0) atTop
    simpa only [Function.comp_def, one_div] using
      (tendsto_neg_atTop_iff.mpr h).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))

/-- The right limit of `F₁` alone gives the right limit of every `Fₖ`. -/
theorem integerObservable_tendsto_zeroRight_of_orderOne
    (hlim : Tendsto (integerObservable 1) (𝓝[>] (0 : ℝ)) atTop) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (integerObservable k) (𝓝[>] (0 : ℝ)) atTop := by
  have hbase := (integerObservable_tendsto_zeroRight_iff 1).mp hlim
  rw [show race (integerKernel 1) = expRace 1 from funext integerRace_one] at hbase
  exact (integerObservable_tendsto_zeroRight_iff k).mpr
    (integerRace_tendsto_atBot_of_orderOne hbase k hk)

private lemma orderOne_race_neg (hpos : ∀ x > 0, 0 < integerObservable 1 x)
    (X : ℝ) (hX : 0 < X) : expRace 1 X < 0 := by
  simpa only [integerObservable, one_div, inv_inv, integerRace_one, neg_pos] using
    hpos (1/X) (one_div_pos.mpr hX)

/-- Positivity of `F₁` on the whole positive half-line suffices for complete
monotonicity at every integer order at least two. -/
theorem integerObservable_completelyMonotone_of_orderOne_pos
    (hpos : ∀ x > 0, 0 < integerObservable 1 x) (k : ℕ) (hk : 2 ≤ k) :
    CompletelyMonotone (integerObservable k) :=
  (integerObservable_completelyMonotone_iff (orderOne_race_neg hpos) k (by omega)).mpr hk

/-- Theorem 2.3 with the two inputs used on pp. 8–9 stated directly for `F₁`. -/
theorem integerTheorem_two_three_of_orderOne
    (hpos : ∀ x > 0, 0 < integerObservable 1 x)
    (hlim : Tendsto (integerObservable 1) (𝓝[>] (0 : ℝ)) atTop) (k : ℕ) (hk : 1 ≤ k) :
    (∀ X > 0, race (integerKernel k) X < 0) ∧
      Tendsto (race (integerKernel k)) atTop atBot ∧
      (CompletelyMonotone (integerObservable k) ↔ 2 ≤ k) := by
  have hsign := orderOne_race_neg hpos
  refine ⟨?_, (integerObservable_tendsto_zeroRight_iff k).mp
    (integerObservable_tendsto_zeroRight_of_orderOne hlim k hk),
    integerObservable_completelyMonotone_iff hsign k hk⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact fun _ hX => integerRace_neg_of_orderOne hsign j hX

end Fujii
