import Fujii.PoissonMultiplier
import Fujii.LevyMultiplier

/-! Finite positive jump measures act by translations and compound Poisson
averages. A jump density positive along the entire tail strictly lowers each
nonconstant profile's maximum on the compact phase group. -/
noncomputable section
open Set MeasureTheory Filter Complex
open scoped Topology
namespace Fujii

structure StrictPhaseContraction (h : PhaseCoefficients) : Prop extends PhaseContraction h where
  strictUpper : ∀ (w : PhaseCoefficients), Summable (fun z ↦ ‖w z‖) → ∀ b : ℝ,
    (∀ v : BetaPhaseGroup, phaseSeries w v.val ≤ b) →
    (∃ v : BetaPhaseGroup, phaseSeries w v.val < b) →
    ∀ u : BetaPhaseGroup, phaseSeries (w*h) u.val < b

/-- Compactness makes the loss at the maximum uniform before applying a second average. -/
lemma StrictPhaseContraction.mul {h k : PhaseCoefficients} (hh : StrictPhaseContraction h)
    (hk : PhaseContraction k) : StrictPhaseContraction (h*k) := by
  refine ⟨hh.toPhaseContraction.mul hk, ?_⟩
  intro w hw b hb hs u
  have hwh := summable_phase_mul hw hh.bound
  have hc : Continuous (fun v : BetaPhaseGroup ↦ phaseSeries (w*h) v.val) :=
    (continuous_phaseSeries hwh).comp continuous_subtype_val
  obtain ⟨v, _, hv⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hle := hk.upper (w*h) hwh (phaseSeries (w*h) v.val) (fun q ↦ hv (mem_univ q)) u
  simpa only [mul_assoc] using hle.trans_lt (hh.strictUpper w hw b hb hs v)

/-- Exponential of the compensated Fourier integral for a backward jump density. -/
def compensatedChar (d : ℝ → ℝ) : PhaseCoefficients := fun z ↦
  Complex.exp (∫ v in Ioi (0:ℝ), levyPhase z.val.im v * (d v : ℂ))

private lemma jumpChar_eq_integral (d : ℝ → ℝ) (z : StripZero) :
    jumpChar d z = ∫ v in Ioi (0:ℝ), (d v : ℂ) * Complex.exp (-((z.val.im : ℂ)*I)*v) := by
  unfold jumpChar
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  dsimp only [betaPhaseOrbit]
  rw [Circle.coe_exp, ofReal_mul, ofReal_neg]
  congr 2 <;> ring

private lemma integrable_jump_factor {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0)) (z : StripZero) :
    IntegrableOn (fun v : ℝ ↦ (d v : ℂ) * Complex.exp (-((z.val.im : ℂ)*I)*v)) (Ioi 0) := by
  have hc : Continuous (fun v : ℝ ↦ Complex.exp (-((z.val.im : ℂ)*I)*v)) := by fun_prop
  apply hd.norm.mono' (hd.ofReal.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro v
  simp [Complex.norm_exp, Complex.mul_re]

/-- Compensation of a finite jump measure contributes its first moment as a common shift. -/
private lemma compensatedChar_factor {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0))
    (hv : IntegrableOn (fun v ↦ v*d v) (Ioi 0)) {m : ℝ}
    (hm : ∫ v in Ioi (0:ℝ), d v = m) (hm0 : m ≠ 0) :
    compensatedChar d = poissonChar m (jumpChar (fun v ↦ d v/m)) *
      (fun z ↦ (betaPhaseOrbit (∫ v in Ioi (0:ℝ), v*d v) z : ℂ)) := by
  ext z
  let g := z.val.im
  have hph (v : ℝ) : levyPhase g v * (d v : ℂ) =
      ((d v : ℂ)*Complex.exp (-((g:ℂ)*I)*v) - (d v : ℂ)) + (g:ℂ)*I*((v*d v : ℝ):ℂ) := by
    simp only [levyPhase, ofReal_mul]; ring
  have hj : jumpChar (fun v ↦ d v/m) z = jumpChar d z / (m:ℂ) := by
    rw [jumpChar_eq_integral, jumpChar_eq_integral, ← integral_div]
    apply integral_congr_ae
    exact Eventually.of_forall fun v ↦ by dsimp only; rw [ofReal_div]; ring
  change Complex.exp (∫ v in Ioi (0:ℝ), levyPhase g v * (d v:ℂ)) =
    Complex.exp ((m:ℂ)*(jumpChar (fun v ↦ d v/m) z-1)) * (Circle.exp (g*(∫ v in Ioi (0:ℝ), v*d v)) : ℂ)
  rw [Circle.coe_exp, ← Complex.exp_add, hj]
  simp_rw [hph]
  have h1 : IntegrableOn (fun v : ℝ ↦ (d v : ℂ)*Complex.exp (-((g:ℂ)*I)*v)) (Ioi 0) := integrable_jump_factor hd z
  have h2 : IntegrableOn (fun v : ℝ ↦ (d v : ℂ)*Complex.exp (-((g:ℂ)*I)*v) - (d v:ℂ)) (Ioi 0) := h1.sub hd.ofReal
  have h3 : IntegrableOn (fun v : ℝ ↦ (g:ℂ)*I*((v*d v : ℝ):ℂ)) (Ioi 0) := hv.ofReal.const_mul _
  have hsub : (∫ v in Ioi (0:ℝ), (d v:ℂ)*Complex.exp (-((g:ℂ)*I)*v) - (d v:ℂ)) =
      (∫ v in Ioi (0:ℝ), (d v:ℂ)*Complex.exp (-((g:ℂ)*I)*v)) - (∫ v in Ioi (0:ℝ), (d v:ℂ)) := integral_sub h1 hd.ofReal
  have hcast (f : ℝ → ℝ) : (∫ v in Ioi (0:ℝ), (f v:ℂ)) = ((∫ v in Ioi (0:ℝ), f v : ℝ):ℂ) := integral_ofReal
  rw [integral_add h2 h3, hsub, integral_const_mul, hcast d, hcast (fun v ↦ v*d v), hm, ofReal_mul]
  rw [show (∫ v in Ioi (0:ℝ), (d v:ℂ)*Complex.exp (-((g:ℂ)*I)*v)) = jumpChar d z from (jumpChar_eq_integral d z).symm]
  congr 1
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0
  field_simp [hmC] <;> ring

private lemma mass_nonneg_ae {d : ℝ → ℝ} (hn : ∀ v > (0:ℝ), 0 ≤ d v) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] d := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with v hv using hn v hv

lemma phaseContraction_compensatedChar {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0))
    (hv : IntegrableOn (fun v ↦ v*d v) (Ioi 0)) (hn : ∀ v > (0:ℝ), 0 ≤ d v) :
    PhaseContraction (compensatedChar d) := by
  let m := ∫ v in Ioi (0:ℝ), d v
  have hm : 0 ≤ m := integral_nonneg_of_ae (mass_nonneg_ae hn)
  rcases hm.eq_or_lt with hzero | hpos
  · have he := (integral_eq_zero_iff_of_nonneg_ae (mass_nonneg_ae hn) hd).mp hzero.symm
    have hchar : compensatedChar d = 1 := by
      ext z
      unfold compensatedChar
      rw [show (∫ v in Ioi (0:ℝ), levyPhase z.val.im v * (d v:ℂ)) = 0 by
        apply integral_eq_zero_of_ae
        filter_upwards [he] with v hv'
        change d v = 0 at hv'
        simp [hv']]
      simp
    rw [hchar]; exact phaseContraction_one
  · rw [compensatedChar_factor hd hv rfl hpos.ne']
    have hj := phaseContraction_jumpChar (hd.div_const m) (fun v hv' ↦ div_nonneg (hn v hv') hm)
      (by rw [integral_div]; exact div_self hpos.ne')
    exact (phaseContraction_poissonChar hm hj).mul (phaseContraction_orbit _)

lemma strictPhaseContraction_compensatedChar {d : ℝ → ℝ} (hd : IntegrableOn d (Ioi 0))
    (hv : IntegrableOn (fun v ↦ v*d v) (Ioi 0)) (hn : ∀ v > (0:ℝ), 0 ≤ d v)
    (hp : ∀ v > (1:ℝ), 0 < d v) : StrictPhaseContraction (compensatedChar d) := by
  let m := ∫ v in Ioi (0:ℝ), d v
  have hm : 0 < m := (setIntegral_pos_iff_support_of_nonneg_ae (mass_nonneg_ae hn) hd).mpr (by
    apply (isOpen_Ioi.measure_pos volume (nonempty_Ioi : (Ioi (1:ℝ)).Nonempty)).trans_le (measure_mono _)
    intro v hv'
    exact ⟨(hp v hv').ne', show (0:ℝ) < v from lt_trans (by norm_num : (0:ℝ) < 1) hv'⟩)
  let p := fun v ↦ d v/m
  have hpi : IntegrableOn p (Ioi 0) := hd.div_const m
  have hpn : ∀ v > (0:ℝ), 0 ≤ p v := fun v h ↦ div_nonneg (hn _ h) hm.le
  have hpm : ∫ v in Ioi (0:ℝ), p v = 1 := by rw [show (∫ v in Ioi (0:ℝ), p v) = m/m from integral_div ..]; exact div_self hm.ne'
  have hj := phaseContraction_jumpChar hpi hpn hpm
  have hs : StrictPhaseContraction (poissonChar m (jumpChar p)) := by
    refine ⟨phaseContraction_poissonChar hm.le hj, ?_⟩
    intro w hw b hb hsub u
    exact phaseSeries_poissonChar_lt hm hj hw hb u (phaseSeries_jumpChar_lt hpi hpn hpm
      (fun v hv' ↦ div_pos (hp _ hv') hm) hw hb hsub u)
  rw [compensatedChar_factor hd hv rfl hm.ne']
  exact hs.mul (phaseContraction_orbit _)

end Fujii
