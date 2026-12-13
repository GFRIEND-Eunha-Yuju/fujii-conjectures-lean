import Fujii.HalfOrbit
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Fourier multipliers of averages of translations on the compact beta-zero phase group. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Fujii

abbrev PhaseCoefficients := StripZero → ℂ

def phaseSeries (w : PhaseCoefficients) (u : BetaPhaseSpace) : ℝ :=
  (∑' z : StripZero, w z * (u z : ℂ)).re

structure PhaseContraction (h : PhaseCoefficients) : Prop where
  bound : ∀ z, ‖h z‖ ≤ 1
  upper : ∀ (w : PhaseCoefficients), Summable (fun z ↦ ‖w z‖) → ∀ b : ℝ,
    (∀ u : BetaPhaseGroup, phaseSeries w u.val ≤ b) →
    ∀ u : BetaPhaseGroup, phaseSeries (w*h) u.val ≤ b

lemma summable_phase_mul {w h : PhaseCoefficients} (hw : Summable (fun z ↦ ‖w z‖))
    (hh : ∀ z, ‖h z‖ ≤ 1) : Summable (fun z ↦ ‖(w*h) z‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _ hw
  intro z
  simpa only [Pi.mul_apply, norm_mul, mul_one] using mul_le_mul_of_nonneg_left (hh z) (norm_nonneg (w z))

lemma continuous_phaseSeries {w : PhaseCoefficients} (hw : Summable (fun z ↦ ‖w z‖)) :
    Continuous (phaseSeries w) := by
  apply Complex.continuous_re.comp
  apply continuous_tsum (f := fun z (u : BetaPhaseSpace) ↦ w z * (u z : ℂ)) _ hw
  · intro z u; rw [norm_mul, Circle.norm_coe, mul_one]
  · intro z; exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply z))

lemma phaseContraction_one : PhaseContraction (1 : PhaseCoefficients) :=
  ⟨by simp, fun w _ b hb u ↦ by simpa using hb u⟩

lemma PhaseContraction.mul {h k : PhaseCoefficients} (hh : PhaseContraction h) (hk : PhaseContraction k) :
    PhaseContraction (h*k) := by
  refine ⟨fun z ↦ ?_, fun w hw b hb u ↦ ?_⟩
  · simpa only [Pi.mul_apply, norm_mul, one_mul] using mul_le_mul (hh.bound z) (hk.bound z) (norm_nonneg _) zero_le_one
  · simpa only [mul_assoc] using hk.upper (w*h) (summable_phase_mul hw hh.bound) b (hh.upper w hw b hb) u

lemma PhaseContraction.pow {h : PhaseCoefficients} (hh : PhaseContraction h) (n : ℕ) :
    PhaseContraction (h^n) := by
  induction n with
  | zero => simpa using phaseContraction_one
  | succ n ih => simpa only [pow_succ] using ih.mul hh

lemma PhaseContraction.limit {H : ℕ → PhaseCoefficients} {h : PhaseCoefficients}
    (hH : ∀ n, PhaseContraction (H n)) (hh : ∀ z, Tendsto (fun n ↦ H n z) atTop (𝓝 (h z))) :
    PhaseContraction h := by
  refine ⟨fun z ↦ le_of_tendsto' (hh z).norm (fun n ↦ (hH n).bound z), fun w hw b hb u ↦ ?_⟩
  apply le_of_tendsto' (x := atTop (α := ℕ)) (f := fun n ↦ phaseSeries (w * H n) u.val) _ (fun n ↦ (hH n).upper w hw b hb u)
  unfold phaseSeries
  apply Complex.continuous_re.continuousAt.tendsto.comp
  apply tendsto_tsum_of_dominated_convergence (f := fun n z ↦ (w*H n) z * (u.val z : ℂ)) (g := fun z ↦ (w*h) z * (u.val z : ℂ)) hw
  · intro z
    exact (tendsto_const_nhds.mul (hh z)).mul tendsto_const_nhds
  · apply Eventually.of_forall
    intro n z
    simp only [Pi.mul_apply, norm_mul, Circle.norm_coe, mul_one]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ((hH n).bound z) (norm_nonneg (w z))

/-- A common shift of every zero ordinate preserves upper bounds. -/
lemma phaseContraction_orbit (s : ℝ) : PhaseContraction (fun z ↦ (betaPhaseOrbit s z : ℂ)) := by
  refine ⟨fun z ↦ (Circle.norm_coe _).le, fun w hw b hb u ↦ ?_⟩
  let v : BetaPhaseGroup := ⟨u.val * betaPhaseOrbit s, betaPhaseGroup.mul_mem u.property (betaPhaseOrbit_mem_group _)⟩
  convert hb v using 1
  unfold phaseSeries
  congr 1
  apply tsum_congr
  intro z
  change (w z * _) * (u.val z : ℂ) = w z * ↑(u.val z * betaPhaseOrbit s z)
  rw [Circle.coe_mul]; ring

/-- A positive density of total mass one on the backward half-line. -/
def jumpChar (d : ℝ → ℝ) (z : StripZero) : ℂ :=
  ∫ v in Ioi (0:ℝ), (d v : ℂ) * (betaPhaseOrbit (-v) z : ℂ)

private lemma jump_term_int {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0)) (z : StripZero) :
    IntegrableOn (fun v : ℝ ↦ (d v : ℂ) * (betaPhaseOrbit (-v) z : ℂ)) (Ioi 0) := by
  have hc : Continuous (fun v : ℝ ↦ (betaPhaseOrbit (-v) z : ℂ)) :=
    continuous_subtype_val.comp ((continuous_apply z).comp (continuous_betaPhaseOrbit.comp continuous_neg))
  apply hd.norm.mono' (hd.ofReal.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact Eventually.of_forall fun v ↦ by simp

lemma phaseSeries_jumpChar {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0))
    {w : PhaseCoefficients} (hw : Summable (fun z ↦ ‖w z‖)) (u : BetaPhaseSpace) :
    phaseSeries (w*jumpChar d) u = ∫ v in Ioi (0:ℝ), d v * phaseSeries w (u * betaPhaseOrbit (-v)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let f (z : StripZero) (v : ℝ) := (w z * (u z : ℂ)) * ((d v : ℂ) * (betaPhaseOrbit (-v) z : ℂ))
  have hint (z) : Integrable (f z) μ := (jump_term_int hd z).const_mul _
  have hsum : Summable (fun z ↦ ∫ v, ‖f z v‖ ∂μ) := by
    simpa only [f, norm_mul, Circle.norm_coe, mul_one, norm_real, integral_const_mul] using hw.mul_right (∫ v, ‖d v‖ ∂μ)
  have h1 : ∀ z, (w*jumpChar d) z * (u z : ℂ) = ∫ v, f z v ∂μ := by
    intro z
    rw [show (∫ v, f z v ∂μ) = (w z * (u z : ℂ)) * jumpChar d z from integral_const_mul ..]
    change (w z * _) * _ = _; ring
  have h2 (v : ℝ) : (∑' z, f z v) = (d v : ℂ) * ∑' z, w z * ((u*betaPhaseOrbit (-v)) z : ℂ) := by
    rw [← tsum_mul_left]; apply tsum_congr; intro z
    simp only [f, Pi.mul_apply, Circle.coe_mul]; ring
  unfold phaseSeries
  simp_rw [h1]
  rw [integral_tsum_of_summable_integral_norm hint hsum]
  have hI : Integrable (fun v ↦ ∑' z, f z v) μ := by
    simp_rw [h2]
    have hc : Continuous (fun v : ℝ ↦ ∑' z, w z * ((u * betaPhaseOrbit (-v)) z : ℂ)) := by
      apply continuous_tsum _ hw
      · intro z v; simp only [norm_mul, Circle.norm_coe, mul_one, le_refl]
      · intro z; exact continuous_const.mul (continuous_subtype_val.comp ((continuous_apply z).comp (continuous_const.mul (continuous_betaPhaseOrbit.comp continuous_neg))))
    apply (hd.norm.mul_const (∑' z, ‖w z‖)).mono' (hd.ofReal.aestronglyMeasurable.mul hc.aestronglyMeasurable)
    apply Eventually.of_forall; intro v
    have ht (z : StripZero) : ‖w z * ((u * betaPhaseOrbit (-v)) z : ℂ)‖ = ‖w z‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
    change ‖(d v : ℂ) * _‖ ≤ ‖d v‖ * _
    rw [norm_mul, norm_real]
    have hs : Summable (fun z ↦ ‖w z * ((u * betaPhaseOrbit (-v)) z : ℂ)‖) := by simpa only [ht] using hw
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr ht)) (norm_nonneg (d v))
  change RCLike.re (K := ℂ) (∫ v, ∑' z, f z v ∂μ) = _
  rw [← integral_re hI]
  apply integral_congr_ae
  exact Eventually.of_forall fun v ↦ by
    change (∑' z, f z v).re = _
    simp only [h2, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

lemma integrable_weighted_phase {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0)) {w : PhaseCoefficients}
    (hw : Summable (fun z ↦ ‖w z‖)) (u : BetaPhaseSpace) :
    IntegrableOn (fun v : ℝ ↦ d v * phaseSeries w (u*betaPhaseOrbit (-v))) (Ioi 0) := by
  have hc : Continuous (fun v : ℝ ↦ phaseSeries w (u*betaPhaseOrbit (-v))) := (continuous_phaseSeries hw).comp (continuous_const.mul (continuous_betaPhaseOrbit.comp continuous_neg))
  apply (hd.norm.mul_const (∑' z, ‖w z‖)).mono' (hd.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro v
  have ht (z : StripZero) : ‖w z * ((u * betaPhaseOrbit (-v)) z : ℂ)‖ = ‖w z‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  have hs : Summable fun z ↦ ‖w z * ((u * betaPhaseOrbit (-v)) z : ℂ)‖ := by simpa only [ht] using hw
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr ht))

lemma phaseContraction_jumpChar {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0))
    (hn : ∀ v > (0:ℝ), 0 ≤ d v) (hm : ∫ v in Ioi (0:ℝ), d v = 1) : PhaseContraction (jumpChar d) := by
  refine ⟨fun z ↦ ?_, fun w hw b hb u ↦ ?_⟩
  · apply (norm_integral_le_integral_norm _).trans
    rw [← hm]; apply le_of_eq; apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    simp [Real.norm_eq_abs, abs_of_nonneg (hn v hv)]
  · rw [phaseSeries_jumpChar hd hw]
    calc
      _ ≤ ∫ v in Ioi (0:ℝ), d v*b := by
        apply integral_mono_ae (integrable_weighted_phase hd hw _) (hd.mul_const b)
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
        exact mul_le_mul_of_nonneg_left (hb ⟨_,betaPhaseGroup.mul_mem u.property (betaPhaseOrbit_mem_group _)⟩) (hn v hv)
      _ = b := by rw [integral_mul_const,hm,one_mul]

end Fujii
