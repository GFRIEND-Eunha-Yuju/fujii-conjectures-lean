import Fujii.FractionalLaplaceRepresentation
import Fujii.Derivatives

/-! Differentiation of the §3 Laplace integral at every positive inverse scale. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace Fujii

private def momentTerm (a q : ℝ) (j : ℕ) (z t : ℝ) : ℝ :=
  Real.exp (-(z*t)) * ((-t)^j * fractionalLaplaceDensity a q t)

private lemma momentTerm_measurable {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (j : ℕ) (z : ℝ) :
    AEStronglyMeasurable (momentTerm a q j z) (volume.restrict (Ioi 0)) := by
  have he : Continuous (fun t : ℝ => Real.exp (-(z*t))) := by fun_prop
  have hp : Continuous (fun t : ℝ => (-t)^j) := by fun_prop
  exact (he.continuousOn.mul (hp.continuousOn.mul (continuousOn_fractionalLaplaceDensity ha hq))).aestronglyMeasurable measurableSet_Ioi

private lemma momentTerm_bound {a q C : ℝ}
    (hC : ∀ t > 0, ‖fractionalLaplaceDensity a q t‖ ≤ C * t^(2/a-1))
    (j : ℕ) {d z t : ℝ} (hdz : d ≤ z) (ht : 0 < t) :
    ‖momentTerm a q j z t‖ ≤ C * (Real.exp (-(d*t)) * t^((j:ℝ)+(2/a-1))) := by
  rw [momentTerm, norm_mul, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg ht.le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_add ht, Real.rpow_natCast]
  have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdz ht.le))
  calc _ ≤ Real.exp (-(d*t)) * (t^j * (C * t^(2/a-1))) :=
         mul_le_mul he (mul_le_mul_of_nonneg_left (hC t ht) (pow_nonneg ht.le _))
           (mul_nonneg (pow_nonneg ht.le _) (norm_nonneg _)) (Real.exp_pos _).le
       _ = _ := by ring

private lemma momentMajorant_integrable {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(d*t)) * t ^ ((j:ℝ)+(2/a-1))) (Ioi 0) :=
  integrableOn_fractionalLaplace_weight hd (by linarith [Nat.cast_nonneg (α := ℝ) j, div_pos (by norm_num : (0:ℝ)<2) ha])

private lemma momentTerm_integrable {a q z : ℝ} (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) (j : ℕ) :
    IntegrableOn (momentTerm a q j z) (Ioi 0) := by
  obtain ⟨C,hC⟩ := fractionalLaplaceDensity_bound ha hq
  exact ((momentMajorant_integrable ha hz j).const_mul C).mono' (momentTerm_measurable ha hq j z)
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun _ ht => momentTerm_bound hC j le_rfl ht)

private lemma moment_hasDerivAt {a q z : ℝ} (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) (j : ℕ) :
    HasDerivAt (fun y => 1/a * ∫ t in Ioi (0:ℝ), momentTerm a q j y t)
      (1/a * ∫ t in Ioi (0:ℝ), momentTerm a q (j+1) z t) z := by
  obtain ⟨C,hC⟩ := fractionalLaplaceDensity_bound ha hq
  apply HasDerivAt.const_mul
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := momentTerm a q (j+1))
    (Ioi_mem_nhds (half_lt_self hz)) (Eventually.of_forall (momentTerm_measurable ha hq j))
    (momentTerm_integrable ha hq hz j) (momentTerm_measurable ha hq (j+1) z) ?_
    ((momentMajorant_integrable ha (half_pos hz) (j+1)).const_mul C) ?_).2
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact fun y hy => momentTerm_bound hC (j+1) (le_of_lt hy) ht
  · filter_upwards with t
    intro y _
    have h := (((hasDerivAt_id y).mul_const t).neg.exp).mul_const ((-t)^j * fractionalLaplaceDensity a q t)
    convert h using 1 <;> simp [momentTerm, pow_succ, mul_assoc, mul_comm, mul_left_comm]

/-- The ordinary iterated derivatives of the race observable on the open half-line. -/
theorem fractionalRace_rescaled_add_one_iteratedDeriv {a q z : ℝ}
    (ha : 0 < a) (hq : 0 < q) (j : ℕ) (hz : 0 < z) :
    iteratedDeriv j (fun y : ℝ => -fractionalRace a (q+1) (y^(-1/a))) z =
      1/a * ∫ t in Ioi (0:ℝ), Real.exp (-(z*t)) * ((-t)^j * fractionalLaplaceDensity a q t) := by
  induction j generalizing z with
  | zero => simpa only [iteratedDeriv_zero, pow_zero, one_mul, fractionalLaplaceDensity] using fractionalRace_rescaled_add_one_laplace ha hq hz
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have h : iteratedDeriv j (fun y : ℝ => -fractionalRace a (q+1) (y^(-1/a))) =ᶠ[𝓝 z]
        (fun y => 1/a * ∫ t in Ioi (0:ℝ), momentTerm a q j y t) := by
      filter_upwards [Ioi_mem_nhds hz] with y hy using ih hy
    exact h.deriv_eq.trans (moment_hasDerivAt ha hq hz j).deriv

private lemma signedTerm (a q z t : ℝ) (j : ℕ) :
    (-1:ℝ)^j * momentTerm a q j z t = Real.exp (-(z*t)) * (t^j * fractionalLaplaceDensity a q t) := by
  have h : (-1:ℝ)^j * (-t)^j = t^j := by rw [← mul_pow]; simp
  unfold momentTerm; rw [← h]; ring

theorem fractionalLaplace_signedMoment_integrable {a q z : ℝ}
    (ha : 0 < a) (hq : 0 < q) (j : ℕ) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-(z*t)) * (t^j * fractionalLaplaceDensity a q t)) (Ioi 0) :=
  ((momentTerm_integrable ha hq hz j).const_mul ((-1:ℝ)^j)).congr (.of_forall fun t => signedTerm a q z t j)

/-- All signed derivatives are moments of the same continuous signed density. -/
theorem fractionalRace_rescaled_add_one_signedDeriv {a q z : ℝ} (ha : 0 < a) (hq : 0 < q)
    (j : ℕ) (hz : 0 < z) :
    (-1:ℝ)^j * iteratedDeriv j (fun y : ℝ => -fractionalRace a (q+1) (y^(-1/a))) z =
      1/a * ∫ t in Ioi (0:ℝ), Real.exp (-(z*t)) * (t^j * fractionalLaplaceDensity a q t) := by
  rw [fractionalRace_rescaled_add_one_iteratedDeriv ha hq j hz, mul_left_comm, ← integral_const_mul]
  congr 1; exact integral_congr_ae (.of_forall fun t => signedTerm a q z t j)

theorem fractionalRace_rescaled_add_one_smooth {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ContDiffOn ℝ ∞ (fun y : ℝ => -fractionalRace a (q+1) (y^(-1/a))) (Ioi 0) := by
  apply contDiffOn_of_differentiableOn_deriv
  intro j _ z hz
  have h : iteratedDerivWithin j (fun y : ℝ => -fractionalRace a (q+1) (y^(-1/a))) (Ioi 0) =ᶠ[𝓝 z]
      (fun y => 1/a * ∫ t in Ioi (0:ℝ), momentTerm a q j y t) := by
    filter_upwards [Ioi_mem_nhds (show 0 < z from hz)] with y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).trans (fractionalRace_rescaled_add_one_iteratedDeriv ha hq j hy)
  exact ((moment_hasDerivAt ha hq hz j).congr_of_eventuallyEq h).differentiableAt.differentiableWithinAt

theorem fractionalRace_rescaled_completelyMonotone_of_density_nonneg {a q : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hd : ∀ t > 0, 0 ≤ fractionalLaplaceDensity a q t) :
    CompletelyMonotone (fun z : ℝ => -fractionalRace a (q+1) (z^(-1/a))) := by
  refine ⟨fractionalRace_rescaled_add_one_smooth ha hq, fun j z hz => ?_⟩
  rw [fractionalRace_rescaled_add_one_signedDeriv ha hq j hz]
  apply mul_nonneg (one_div_pos.mpr ha).le (setIntegral_nonneg measurableSet_Ioi ?_)
  exact fun t ht => mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg (le_of_lt ht) _) (hd t ht))

end Fujii
