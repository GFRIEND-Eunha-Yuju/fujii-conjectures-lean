import Fujii.PhaseMultiplier

/-! Finite-intensity jump measures act on the compact zero-phase group by compound
Poisson averages. Strictness follows already from the one-jump term. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology
namespace Fujii

private def poissonWeight (l : ℝ) (n : ℕ) := Real.exp (-l) * (l^n / n.factorial)

private lemma poissonWeight_sum (l : ℝ) : HasSum (poissonWeight l) 1 := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp l).mul_left (Real.exp (-l))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hs
  exact hs

private lemma poissonWeight_nonneg {l : ℝ} (hl : 0 ≤ l) (n : ℕ) : 0 ≤ poissonWeight l n := by
  unfold poissonWeight; positivity

/-- Fourier multiplier of the compound Poisson distribution with intensity `l` and
single-jump characteristic function `h`. -/
def poissonChar (l : ℝ) (h : PhaseCoefficients) : PhaseCoefficients :=
  fun z ↦ Complex.exp ((l : ℂ) * (h z - 1))

private lemma poissonChar_series (l : ℝ) (h : PhaseCoefficients) (z : StripZero) :
    poissonChar l h z = ∑' n, (poissonWeight l n : ℂ) * (h z)^n := by
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((l:ℂ)*h z)).tsum_eq
  rw [← Complex.exp_eq_exp_ℂ] at hs
  unfold poissonChar
  rw [mul_sub, mul_one, sub_eq_add_neg, add_comm, Complex.exp_add, ← hs, ← tsum_mul_left]
  apply tsum_congr; intro n
  simp only [poissonWeight, ofReal_mul, ofReal_div, ofReal_pow, ofReal_natCast,
    ofReal_exp, ofReal_neg, mul_pow]; ring

private lemma norm_phaseSeries_le {w : PhaseCoefficients} (hw : Summable fun z ↦ ‖w z‖) (u : BetaPhaseSpace) :
    |phaseSeries w u| ≤ ∑' z, ‖w z‖ := by
  have he (z : StripZero) : ‖w z * (u z : ℂ)‖ = ‖w z‖ := by simp
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm (by simpa only [he] using hw)).trans_eq (tsum_congr he))

private lemma summable_poisson_phases {l : ℝ} (hl : 0 ≤ l) {h w : PhaseCoefficients}
    (hh : PhaseContraction h) (hw : Summable fun z ↦ ‖w z‖) (u : BetaPhaseSpace) :
    Summable fun n ↦ poissonWeight l n * phaseSeries (w*h^n) u := by
  apply ((poissonWeight_sum l).summable.mul_right (∑' z, ‖w z‖)).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonWeight_nonneg hl _)]
  apply mul_le_mul_of_nonneg_left _ (poissonWeight_nonneg hl _)
  have hs := summable_phase_mul hw (hh.pow n).bound
  apply (norm_phaseSeries_le hs u).trans (hs.tsum_le_tsum _ hw)
  intro z
  simpa only [Pi.mul_apply, norm_mul, mul_one] using mul_le_mul_of_nonneg_left ((hh.pow n).bound z) (norm_nonneg (w z))

lemma phaseSeries_poissonChar {l : ℝ} (hl : 0 ≤ l) {h w : PhaseCoefficients} (hh : PhaseContraction h)
    (hw : Summable fun z ↦ ‖w z‖) (u : BetaPhaseSpace) :
    phaseSeries (w*poissonChar l h) u = ∑' n, poissonWeight l n * phaseSeries (w*h^n) u := by
  let f (n : ℕ) (z : StripZero) := (poissonWeight l n : ℂ)*((w z * (h z)^n)*(u z : ℂ))
  have hj : Summable (Function.uncurry f) := by
    apply ((poissonWeight_sum l).summable.mul_of_nonneg hw (poissonWeight_nonneg hl) (fun _ ↦ norm_nonneg _)).of_norm_bounded
    rintro ⟨n,z⟩
    simp only [Function.uncurry, f, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (poissonWeight_nonneg hl _), Circle.norm_coe, mul_one]
    apply mul_le_mul_of_nonneg_left _ (poissonWeight_nonneg hl _)
    simpa only [Pi.pow_apply, mul_one] using mul_le_mul_of_nonneg_left ((hh.pow n).bound z) (norm_nonneg (w z))
  have he (z : StripZero) : (w*poissonChar l h) z * (u z : ℂ) = ∑' n, f n z := by
    simp only [Pi.mul_apply, poissonChar_series, ← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun n ↦ by dsimp [f]; ring
  unfold phaseSeries
  simp_rw [he]
  have hp : Summable (fun n ↦ ∑' z, f n z) := hj.prod
  rw [hj.tsum_comm, Complex.re_tsum hp]
  apply tsum_congr; intro n
  dsimp only [f]; rw [tsum_mul_left, Complex.mul_re]; simp only [Pi.pow_apply, Pi.mul_apply, ofReal_re, ofReal_im, zero_mul, sub_zero]

lemma phaseContraction_poissonChar {l : ℝ} (hl : 0 ≤ l) {h : PhaseCoefficients} (hh : PhaseContraction h) :
    PhaseContraction (poissonChar l h) := by
  refine ⟨fun z ↦ ?_, fun w hw b hb u ↦ ?_⟩
  · rw [poissonChar, Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re]
    exact mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr ((Complex.re_le_norm _).trans (hh.bound z)))
  · rw [phaseSeries_poissonChar hl hh hw]
    calc
      _ ≤ ∑' n, poissonWeight l n * b := (summable_poisson_phases hl hh hw _).tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_left ((hh.pow n).upper w hw b hb u) (poissonWeight_nonneg hl n)) ((poissonWeight_sum l).summable.mul_right b)
      _ = b := by rw [tsum_mul_right, (poissonWeight_sum l).tsum_eq, one_mul]

lemma phaseSeries_poissonChar_lt {l : ℝ} (hl : 0 < l) {h w : PhaseCoefficients} (hh : PhaseContraction h)
    (hw : Summable fun z ↦ ‖w z‖) {b : ℝ} (hb : ∀ v : BetaPhaseGroup, phaseSeries w v.val ≤ b)
    (u : BetaPhaseGroup) (hs : phaseSeries (w*h) u.val < b) : phaseSeries (w*poissonChar l h) u.val < b := by
  rw [phaseSeries_poissonChar hl.le hh hw]
  calc
    _ < ∑' n, poissonWeight l n * b := Summable.tsum_lt_tsum (i := 1)
      (fun n ↦ mul_le_mul_of_nonneg_left ((hh.pow n).upper w hw b hb u) (poissonWeight_nonneg hl.le n))
      (mul_lt_mul_of_pos_left (by simpa using hs) (by simp [poissonWeight, hl, Real.exp_pos]))
      (summable_poisson_phases hl.le hh hw _) ((poissonWeight_sum l).summable.mul_right b)
    _ = b := by rw [tsum_mul_right, (poissonWeight_sum l).tsum_eq, one_mul]

/-- A strictly positive jump density on the entire tail meets an open set of submaximal
values on every backward trajectory, even when the ordinates satisfy rational relations. -/
lemma phaseSeries_jumpChar_lt {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0)) (hn : ∀ v > (0:ℝ), 0 ≤ d v)
    (hm : ∫ v in Ioi (0:ℝ), d v = 1) (hp : ∀ v > (1:ℝ), 0 < d v) {w : PhaseCoefficients}
    (hw : Summable fun z ↦ ‖w z‖) {b : ℝ} (hb : ∀ v : BetaPhaseGroup, phaseSeries w v.val ≤ b)
    (hs : ∃ v : BetaPhaseGroup, phaseSeries w v.val < b) (u : BetaPhaseGroup) : phaseSeries (w*jumpChar d) u.val < b := by
  let f (t : ℝ) := phaseSeries w (u.val * betaPhaseOrbit (-t))
  have hc : Continuous f := (continuous_phaseSeries hw).comp (continuous_const.mul (continuous_betaPhaseOrbit.comp continuous_neg))
  have hle (t : ℝ) : f t ≤ b := hb ⟨_, betaPhaseGroup.mul_mem u.property (betaPhaseOrbit_mem_group _)⟩
  have hlt : ∃ t > (1:ℝ), f t < b := by
    by_contra! ht
    let u' : BetaPhaseGroup := ⟨u.val * betaPhaseOrbit (-2), betaPhaseGroup.mul_mem u.property (betaPhaseOrbit_mem_group _)⟩
    obtain ⟨v,hv⟩ := hs
    apply hv.not_ge (le_of_le_on_backward_ray (continuous_phaseSeries hw) u' _ v)
    intro t ht'
    change b ≤ phaseSeries w ((u.val * betaPhaseOrbit (-2)) * betaPhaseOrbit (-t))
    rw [mul_assoc, ← betaPhaseOrbit_add, show -2 + -t = -(2+t) by ring]
    exact ht (2+t) (by linarith)
  let μ := volume.restrict (Ioi (0:ℝ))
  have hint : Integrable (fun t ↦ d t*b - d t*f t) μ := (hd.mul_const b).sub (integrable_weighted_phase hd hw _)
  have hnn : 0 ≤ᵐ[μ] (fun t ↦ d t*b - d t*f t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hle t) (hn t ht))
  have hpos := (setIntegral_pos_iff_support_of_nonneg_ae hnn hint).mpr (by
    let O := Ioi (1:ℝ) ∩ {t | f t < b}
    have hO : IsOpen O := isOpen_Ioi.inter (isOpen_lt hc continuous_const)
    obtain ⟨t,ht,ht'⟩ := hlt
    apply (hO.measure_pos volume ⟨t,ht,ht'⟩).trans_le (measure_mono _)
    intro s hs
    exact ⟨(sub_pos.mpr (mul_lt_mul_of_pos_left hs.2 (hp s hs.1))).ne', (show 0 < s from lt_trans (by norm_num : (0:ℝ) < 1) hs.1)⟩)
  rw [integral_sub (hd.mul_const b) (integrable_weighted_phase hd hw _), integral_mul_const, hm, one_mul] at hpos
  rw [phaseSeries_jumpChar hd hw]; exact sub_pos.mp hpos

end Fujii
