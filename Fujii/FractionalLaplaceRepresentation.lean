import Fujii.FractionalLaplaceKernel
import Fujii.RaceContinuity
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Absolute convergence and the explicit Laplace representation of the fractional prime race. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Fujii

/-- The density before the constant factor `1 / a` in the corollary. -/
def fractionalLaplaceDensity (a q t : ℝ) : ℝ := -fractionalRace a q (t ^ (1/a)) / t

private def densityTerm (a q : ℝ) (n : ℕ) (t : ℝ) :=
  -primeCoeff n * (inverseKernel a q (n / t ^ (1/a))).re / t

private lemma density_eq_tsum (a q t : ℝ) : fractionalLaplaceDensity a q t = ∑' n, densityTerm a q n t := by
  simp only [densityTerm, fractionalLaplaceDensity, fractionalRace, race, neg_mul, tsum_neg, tsum_div_const]

private lemma densityTerm_continuousOn {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (n : ℕ) :
    ContinuousOn (densityTerm a q n) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  change ContinuousAt (fun u : ℝ => -primeCoeff n * (inverseKernel a q (n/u^(1/a))).re / u) t
  by_cases hn : n = 0
  · subst n; simpa [primeCoeff] using (continuousAt_const (y := (0:ℝ)) (x := t))
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hp := Real.rpow_pos_of_pos ht (1/a)
  have harg : ContinuousAt (fun u : ℝ => (n:ℝ) / u ^ (1/a)) t :=
    continuousAt_const.div (Real.continuousAt_rpow_const t (1/a) (Or.inl (ne_of_gt ht))) hp.ne'
  have hk := (continuousOn_inverseKernel ha hq).continuousAt (Ioi_mem_nhds (div_pos hn' hp))
  have hk' := hk.tendsto.comp harg.tendsto
  exact ((Complex.continuous_re.tendsto _ |>.comp hk').const_mul _).div tendsto_id (ne_of_gt ht)

theorem continuousOn_fractionalLaplaceDensity {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ContinuousOn (fractionalLaplaceDensity a q) (Ioi 0) := by
  apply continuousOn_of_forall_continuousAt
  intro t ht
  have hpow := Real.continuousAt_rpow_const t (1/a) (Or.inl (ne_of_gt ht))
  exact (tendsto_fractionalRace_params ha hq (Real.rpow_pos_of_pos ht _) tendsto_const_nhds
    tendsto_const_nhds hpow.tendsto).neg.div tendsto_id (ne_of_gt ht)

private def primeMajorant (a q : ℝ) (n : ℕ) := lineMass a q 2 * (n : ℝ) ^ (-(2:ℝ))

private lemma summable_primeMajorant (a q : ℝ) : Summable (primeMajorant a q) :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(2:ℝ) < -1)).mul_left _

private lemma densityTerm_bound {a q t : ℝ} (ha : 0 < a) (hq : 0 < q) (ht : 0 < t) (n : ℕ) :
    ‖densityTerm a q n t‖ ≤ primeMajorant a q n * t ^ (2/a-1) := by
  by_cases hn : n = 0
  · subst n; simp [densityTerm, primeCoeff, primeMajorant, Real.zero_rpow (by norm_num : -(2:ℝ) ≠ 0)]
  let T := t ^ (1/a)
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hT : 0 < T := Real.rpow_pos_of_pos ht _
  have hK := norm_inverseKernel_le (σ := 2) ha hq (div_pos hn' hT) (by norm_num)
  have hp : ((n:ℝ) / T) ^ (-(2:ℝ)) = (n:ℝ) ^ (-(2:ℝ)) * t^(2/a) := by
    rw [Real.div_rpow hn'.le hT.le, Real.rpow_neg hT.le, div_inv_eq_mul]; dsimp only [T]
    rw [← Real.rpow_mul ht.le, show 1/a * 2 = 2/a by ring]
  change ‖-primeCoeff n * (inverseKernel a q (n/T)).re / t‖ ≤ _
  rw [norm_div, norm_mul, norm_neg, Real.norm_of_nonneg ht.le, Real.rpow_sub_one ht.ne', ← mul_div_assoc (primeMajorant a q n)]
  apply div_le_div_of_nonneg_right _ ht.le
  calc ‖primeCoeff n‖ * ‖(inverseKernel a q (n/T)).re‖ ≤ 1 * ‖inverseKernel a q (n/T)‖ :=
         mul_le_mul (abs_primeCoeff_le n) (Complex.abs_re_le_norm _) (norm_nonneg _) zero_le_one
       _ ≤ lineMass a q 2 * (((n:ℝ)/T)^(-(2:ℝ))) := by simpa using hK
       _ = primeMajorant a q n * t^(2/a) := by rw [hp]; unfold primeMajorant; ring

/-- An integrable power at zero and polynomial growth at infinity suffice for all exponential tilts. -/
theorem fractionalLaplaceDensity_bound {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    ∃ C : ℝ, ∀ t > 0, ‖fractionalLaplaceDensity a q t‖ ≤ C * t ^ (2/a-1) := by
  refine ⟨∑' n, primeMajorant a q n, fun t ht => ?_⟩
  rw [density_eq_tsum, ← tsum_mul_right]
  have hw := (summable_primeMajorant a q).mul_right (t ^ (2/a-1))
  have hn := hw.of_nonneg_of_le (fun n => norm_nonneg (densityTerm a q n t)) (densityTerm_bound ha hq ht)
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (densityTerm_bound ha hq ht) hw)

lemma integrableOn_fractionalLaplace_weight {d s : ℝ} (hd : 0 < d) (hs : -1 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-(d*t)) * t^s) (Ioi 0) := by
  simpa only [Real.rpow_one, neg_mul, mul_neg, mul_comm] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hd)

private lemma weightedTerm_bound {a q t : ℝ} (ha : 0 < a) (hq : 0 < q) (ht : 0 < t) (n : ℕ) (z : ℝ) :
    ‖Real.exp (-(z*t)) * densityTerm a q n t‖ ≤ primeMajorant a q n * (Real.exp (-(z*t)) * t^(2/a-1)) := by
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (densityTerm_bound ha hq ht n) (Real.exp_pos _).le

private lemma weightedTerm_integrable {a q z : ℝ} (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) (n : ℕ) :
    IntegrableOn (fun t => Real.exp (-(z*t)) * densityTerm a q n t) (Ioi 0) := by
  have hw := integrableOn_fractionalLaplace_weight hz (show -1 < 2/a-1 by linarith [div_pos (by norm_num : (0:ℝ)<2) ha])
  have hc : Continuous (fun t : ℝ => Real.exp (-(z*t))) := by fun_prop
  exact (hw.const_mul (primeMajorant a q n)).mono' ((hc.continuousOn.mul
    (densityTerm_continuousOn ha hq n)).aestronglyMeasurable measurableSet_Ioi) <|
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t ht => weightedTerm_bound ha hq ht n z

/-- Summability of the integrals of the absolute prime summands, including `|χ₄|`. -/
theorem fractionalLaplace_absolute_prime_sum {a q z : ℝ} (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) :
    Summable (fun n : ℕ => ∫ t in Ioi (0:ℝ), ‖Real.exp (-(z*t)) *
      (-primeCoeff n * (inverseKernel a q (n/t^(1/a))).re / t)‖) := by
  let w := fun t : ℝ => Real.exp (-(z*t)) * t^(2/a-1)
  have hw : IntegrableOn w (Ioi 0) := integrableOn_fractionalLaplace_weight hz
    (by linarith [div_pos (by norm_num : (0:ℝ)<2) ha])
  apply ((summable_primeMajorant a q).mul_right (∫ t in Ioi (0:ℝ), w t)).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _)
  intro n
  rw [← integral_const_mul]
  apply integral_mono_ae (weightedTerm_integrable ha hq hz n).norm (hw.const_mul _)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  exact weightedTerm_bound ha hq ht n z

/-- Absolute convergence of the signed density formula on the open half-line. -/
theorem fractionalRace_laplace_integrable {a q z : ℝ} (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-(z*t)) * (-fractionalRace a q (t^(1/a)) / t)) (Ioi 0) := by
  obtain ⟨C,hC⟩ := fractionalLaplaceDensity_bound ha hq
  have hw := integrableOn_fractionalLaplace_weight hz (show -1 < 2/a-1 by linarith [div_pos (by norm_num : (0:ℝ)<2) ha])
  have hc : Continuous (fun t : ℝ => Real.exp (-(z*t))) := by fun_prop
  apply (hw.const_mul C).mono' ((hc.continuousOn.mul
    (continuousOn_fractionalLaplaceDensity ha hq)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  change ‖Real.exp _ * fractionalLaplaceDensity a q t‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le

/-- The explicit Laplace representation in the last corollary of §3. -/
theorem fractionalRace_rescaled_add_one_laplace {a q z : ℝ} (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) :
    -fractionalRace a (q+1) (z^(-1/a)) =
      1/a * ∫ t in Ioi (0:ℝ), Real.exp (-(z*t)) * (-fractionalRace a q (t^(1/a)) / t) := by
  calc _ = 1/a * ∑' n : ℕ, ∫ t in Ioi (0:ℝ), Real.exp (-(z*t)) * densityTerm a q n t := by
         rw [fractionalRace, race, ← tsum_neg, ← tsum_mul_left]
         apply tsum_congr; intro n
         by_cases hn : n = 0
         · subst n; simp [densityTerm, primeCoeff]
         rw [inverseKernel_re_rescaled_add_one ha hq (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hz,
           ← neg_mul, mul_left_comm, ← integral_const_mul]
         congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro t _
         dsimp [densityTerm]; ring
       _ = 1/a * ∫ t in Ioi (0:ℝ), ∑' n, Real.exp (-(z*t)) * densityTerm a q n t :=
         congrArg (1/a * ·) (integral_tsum_of_summable_integral_norm (weightedTerm_integrable ha hq hz)
           (fractionalLaplace_absolute_prime_sum ha hq hz))
       _ = _ := by congr 1; apply setIntegral_congr_fun measurableSet_Ioi; intro t _
                   dsimp only; rw [tsum_mul_left, ← density_eq_tsum]; rfl

end Fujii
