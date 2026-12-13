import Fujii.LandauConverseStable
import Fujii.LandauConverseEuler
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Probability.Moments.ComplexMGF

/-! A positive Mellin measure constructed from a one-sided bound on the signed prime sum. -/
noncomputable section
open Complex MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Fujii.Landau

private def heat (t : ℝ) := ∑' n : ℕ, primeCoeff n * Real.exp (-(n:ℝ)*t)

private lemma heat_eq (t : ℝ) : heat t = expRace 1 (1/t) := by
  simp [heat, expRace, race, expKernel]

private lemma heat_measurable : Measurable heat :=
  Measurable.tsum fun _ ↦ by fun_prop

private lemma heat_geometric {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ primeCoeff n * Real.exp (-t)^n) (heat t) := by
  have hq : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h : Summable (fun n : ℕ ↦ primeCoeff n * Real.exp (-t)^n) := (summable_geometric_of_lt_one (Real.exp_pos _).le hq).of_norm_bounded
    (fun n ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
      exact mul_le_of_le_one_left (by positivity) (abs_primeCoeff_le _))
  convert h.hasSum using 1
  simp only [heat, ← Real.exp_nat_mul, mul_neg, neg_mul]

private lemma heat_bound {t : ℝ} (ht : 0 < t) : |heat t| ≤ Real.exp (-t)*(1+1/t) := by
  let q := Real.exp (-t)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg := hasSum_geometric_of_lt_one hq.le hq1
  have h := heat_geometric ht
  have hshift : heat t = ∑' n : ℕ, primeCoeff (n+1) * q^(n+1) := by
    rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]; simp [primeCoeff, q]
  have hb (n : ℕ) : ‖primeCoeff (n+1)*q^(n+1)‖ ≤ q^n*q := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hq.le _), ← pow_succ]
    exact mul_le_of_le_one_left (by positivity) (abs_primeCoeff_le _)
  have h0 := hg.mul_right q
  calc
    |heat t| ≤ (1-q)⁻¹*q := by
      rw [hshift, ← Real.norm_eq_abs, ← h0.tsum_eq]
      have hs := (h0.summable.of_norm_bounded hb).norm
      exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb h0.summable)
    _ ≤ _ := by
      change (1-q)⁻¹*q ≤ q*(1+1/t)
      rw [mul_comm]; apply mul_le_mul_of_nonneg_left _ hq.le
      have he : q*(t+1) ≤ 1 := by
        dsimp [q]; rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]; simpa using Real.add_one_le_exp t
      rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hq1)]
      field_simp [ht.ne']; nlinarith

private lemma heat_mellinConvergent {s : ℂ} (hs : 1 < s.re) : MellinConvergent (fun t ↦ (heat t : ℂ)) s := by
  change IntegrableOn (fun t : ℝ ↦ (t : ℂ)^(s-1) * (heat t : ℂ)) (Ioi 0)
  have hm : Measurable (fun t : ℝ ↦ (t : ℂ)^(s-1) * (heat t : ℂ)) :=
    (Complex.measurable_ofReal.pow measurable_const).mul (Complex.measurable_ofReal.comp heat_measurable)
  apply ((Real.GammaIntegral_convergent (zero_lt_one.trans hs)).add
    (Real.GammaIntegral_convergent (sub_pos.mpr hs))).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  calc
    _ ≤ t^(s.re-1)*(Real.exp (-t)*(1+1/t)) := mul_le_mul_of_nonneg_left (heat_bound ht) (by positivity)
    _ = _ := by
      change _ = Real.exp (-t)*t^(s.re-1) + Real.exp (-t)*t^((s.re-1)-1)
      rw [Real.rpow_sub ht (s.re-1) 1, Real.rpow_one]; ring

private lemma prime_heat_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun p : Nat.Primes ↦ (primeCoeff p.val : ℂ) * (Real.exp (-(p.val:ℝ)*t) : ℂ)) (heat t : ℂ) := by
  have hn := (heat_geometric ht).map ofRealCLM ofRealCLM.continuous
  have hn' : HasSum (fun n : ℕ ↦ (primeCoeff n : ℂ) * (Real.exp (-(n:ℝ)*t) : ℂ)) (heat t : ℂ) := by
    simpa only [Function.comp_def, ofRealCLM_apply, ofReal_mul, ← Real.exp_nat_mul, neg_mul, mul_neg] using hn
  apply (hasSum_subtype_iff_of_support_subset (s := {n : ℕ | n.Prime})
    (f := fun n : ℕ ↦ (primeCoeff n : ℂ) * (Real.exp (-(n:ℝ)*t) : ℂ)) ?_).mpr hn'
  intro n hn
  by_contra hp
  exact hn (by simp [primeCoeff, show ¬n.Prime from hp])

private lemma primeCoeff_summable {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes ↦ ‖(primeCoeff p.val : ℂ)‖/(p.val:ℝ)^σ) := by
  refine ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).comp_injective Subtype.val_injective).of_norm_bounded fun p ↦ ?_
  have hpos : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  change ‖‖(primeCoeff p.val : ℂ)‖/(p.val:ℝ)^σ‖ ≤ (p.val:ℝ)^(-σ)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖(primeCoeff p.val : ℂ)‖/(p.val:ℝ)^σ),
    Real.rpow_neg hpos.le, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (by simpa only [norm_real, Real.norm_eq_abs] using abs_primeCoeff_le p.val)

/-- In the absolute-convergence half-plane the Mellin transform of the signed race
in inverse scale is exactly `Gamma * primeSeries`. -/
theorem expRace_one_mellin {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ ↦ (expRace 1 (1/t) : ℂ)) s = Gamma s * primeSeries s := by
  have hm : HasSum (fun p : Nat.Primes ↦ Gamma s * (primeCoeff p.val : ℂ) / ((p.val : ℝ) : ℂ)^s)
      (mellin (fun t ↦ (heat t : ℂ)) s) := by
    refine hasSum_mellin (ι := Nat.Primes) (p := fun p ↦ (p.val : ℝ))
      (a := fun p ↦ (primeCoeff p.val : ℂ)) (F := fun t ↦ (heat t : ℂ)) (s := s) ?_ (zero_lt_one.trans hs) ?_ ?_
    · intro p; exact Or.inr (Nat.cast_pos.mpr p.prop.pos)
    · intro t ht
      exact prime_heat_hasSum t ht
    · exact primeCoeff_summable hs
  calc
    mellin (fun t : ℝ ↦ (expRace 1 (1/t) : ℂ)) s = mellin (fun t : ℝ ↦ (heat t : ℂ)) s := by
      exact congrArg (fun f : ℝ → ℂ ↦ mellin f s) (funext fun t ↦ congrArg ((↑) : ℝ → ℂ) (heat_eq t).symm)
    _ = _ := hm.tsum_eq.symm
    _ = Gamma s * primeSeries s := by
      rw [primeSeries, ← tsum_mul_left]
      apply tsum_congr
      intro p
      simp only [primeAtom, ofReal_natCast, cpow_neg, div_eq_mul_inv, mul_assoc]

private lemma exists_heat_upper {M : ℝ} (hu : ∀ X > 0, expRace 1 X ≤ M) :
    ∃ C : ℝ, ∀ t > 0, heat t ≤ C * Real.exp (-t) := by
  let C := max 2 (max M 0 * Real.exp 1)
  refine ⟨C, fun t ht ↦ ?_⟩
  by_cases h : 1 ≤ t
  · have hdiv : 1/t ≤ 1 := (div_le_one ht).mpr h
    calc
      heat t ≤ |heat t| := le_abs_self _
      _ ≤ _ := (heat_bound ht).trans (by
        rw [mul_comm (Real.exp (-t))]; apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (by linarith : 1+1/t ≤ 2).trans (le_max_left _ _))
  · calc
      heat t ≤ max M 0 := (heat_eq t ▸ hu _ (by positivity)).trans (le_max_left _ _)
      _ ≤ max M 0 * (Real.exp 1 * Real.exp (-t)) := by
        apply le_mul_of_one_le_right (le_max_right _ _); rw [← Real.exp_add]; apply Real.one_le_exp; linarith
      _ ≤ C * Real.exp (-t) := by rw [← mul_assoc]; gcongr; exact le_max_right _ _

/-- An eventual upper bound gives a positive measure whose bilateral Laplace transform
agrees on `re s > 1` with `Gamma s * (C - primeSeries s)`. -/
theorem exists_race_mellin_measure {M : ℝ} (hM : ∀ᶠ X in atTop, expRace 1 X ≤ M) :
    ∃ (C : ℝ) (μ : Measure ℝ), ∀ s : ℂ, 1 < s.re →
      s.re ∈ integrableExpSet Real.log μ ∧ complexMGF Real.log μ s = Gamma s * (C-primeSeries s) := by
  obtain ⟨M',hu⟩ := expRace_bddAbove_of_eventually_le one_pos hM
  obtain ⟨C,hC⟩ := exists_heat_upper hu
  let w (t : ℝ) := C*Real.exp (-t) - heat t
  let d (t : ℝ) := (w t/t).toNNReal
  have hwmeas : Measurable w := (measurable_const.mul (Real.continuous_exp.measurable.comp measurable_id.neg)).sub heat_measurable
  have hd : Measurable d := (hwmeas.div measurable_id).real_toNNReal
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ (d t : ENNReal)
  refine ⟨C, μ, fun s hs ↦ ?_⟩
  have he : MellinConvergent (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s := by
    simpa only [MellinConvergent, smul_eq_mul, ofReal_exp, mul_comm] using Complex.GammaIntegral_convergent (zero_lt_one.trans hs)
  have hm := hasMellin_sub (hasMellin_const_smul he (C : ℂ)).1 (heat_mellinConvergent hs)
  have hw : HasMellin (fun t ↦ (w t : ℂ)) s (Gamma s * (C-primeSeries s)) := by
    have hbase : mellin (fun t : ℝ ↦ (Real.exp (-t) : ℂ)) s = Gamma s := by
      rw [Gamma_eq_integral (zero_lt_one.trans hs)]; simp [mellin, GammaIntegral, smul_eq_mul, ofReal_exp, mul_comm]
    have hpr := expRace_one_mellin hs
    simp_rw [← heat_eq] at hpr
    rw [(hasMellin_const_smul he (C : ℂ)).2, hbase, hpr, smul_eq_mul] at hm
    convert hm using 1
    · ext t; simp [w,smul_eq_mul]
    · ring
  have hi : (fun t : ℝ ↦ d t • exp (s * (Real.log t : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun t : ℝ ↦ (t:ℂ)^(s-1) • (w t:ℂ) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    have htn := ofReal_ne_zero.mpr ht.ne'
    rw [NNReal.smul_def, Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr (hC t ht)) ht.le),
      Complex.real_smul, smul_eq_mul, ofReal_div, cpow_sub _ _ htn, cpow_one, cpow_def_of_ne_zero htn,
      ← ofReal_log ht.le, mul_comm s, div_mul_eq_mul_div]; ring
  have hI : Integrable (fun t : ℝ ↦ exp (s * (Real.log t : ℂ))) μ :=
    (integrable_withDensity_iff_integrable_smul hd).mpr (hw.1.congr hi.symm)
  refine ⟨hI.norm.congr (by simp [norm_exp]), ?_⟩
  exact (integral_withDensity_eq_integral_smul hd _).trans ((integral_congr_ae hi).trans hw.2)

end Fujii.Landau
