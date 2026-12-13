import Fujii.CompensatedContraction
import Fujii.LevyCutoffs

/-! Fourier contraction for the compensated Lévy density of the Gamma ratio.
The jump part above one gives a strict inequality on the compact phase group.
The part at most one follows by taking the limit of finite jump averages. -/
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology
namespace Fujii

private lemma compensatedChar_eq_exp_integral {d : ℝ → ℝ} (hs : ∀ v ≤ 0, d v = 0) (z : StripZero) :
    compensatedChar d z = Complex.exp (∫ v, levyPhase z.val.im v * (d v : ℂ)) := by
  unfold compensatedChar
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun v hv ↦ by
    simp [hs v (le_of_not_gt hv)])]

private lemma frontDensity_vanish {a₁ r₁ a₂ r₂ c v : ℝ} (hv : v ≤ 0) :
    levyFrontDensity a₁ r₁ a₂ r₂ c v = 0 :=
  indicator_of_notMem (fun h : v ∈ Ioc (0 : ℝ) 1 ↦ hv.not_gt h.1) _

private lemma tailDensity_vanish {a₁ r₁ a₂ r₂ c v : ℝ} (hv : v ≤ 0) :
    levyTailDensity a₁ r₁ a₂ r₂ c v = 0 :=
  indicator_of_notMem (not_lt_of_ge (hv.trans zero_le_one)) _

/-- Ordinary upper bounds survive the cutoff limit of the compensated small jumps. -/
lemma phaseContraction_levyFront {a₁ r₁ a₂ r₂ c : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hc : 0 < c) (hD : ∀ v > 0, 0 ≤ levyDensityDiff a₁ r₁ a₂ r₂ c v) :
    PhaseContraction (compensatedChar (levyFrontDensity a₁ r₁ a₂ r₂ c)) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hε⟩
  apply PhaseContraction.limit (H := fun n ↦ compensatedChar (levyTruncFrontDensity a₁ r₁ a₂ r₂ c (ε n)))
  · intro n
    exact phaseContraction_compensatedChar (integrable_levyTruncFrontDensity ha₁ ha₂ hc (hε n) r₁ r₂).integrableOn
      (integrable_mul_levyTruncFrontDensity ha₁ ha₂ hc (hε n) r₁ r₂).integrableOn
      (fun v _ ↦ levyTruncFrontDensity_nonneg (hε n).le hD v)
  · intro z
    have hz (n : ℕ) (v : ℝ) (hv : v ≤ 0) : levyTruncFrontDensity a₁ r₁ a₂ r₂ c (ε n) v = 0 :=
      indicator_of_notMem (fun h : v ∈ Ioc (ε n) 1 ↦ hv.not_gt ((hε n).trans h.1)) _
    simp_rw [compensatedChar_eq_exp_integral (hz _), compensatedChar_eq_exp_integral (fun v hv ↦ frontDensity_vanish hv)]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_integral_levyTruncFrontDensity ha₁ ha₂ hc r₁ r₂ z.val.im).comp hlim)

/-- A positive jump-density difference strictly lowers the maximum of any
nonconstant profile. The density may have infinite total mass at the origin. -/
lemma strictPhaseContraction_densityDiff {a₁ r₁ a₂ r₂ c : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hc : 0 < c)
    (hD : ∀ v > 0, 0 < levyDensityDiff a₁ r₁ a₂ r₂ c v) :
    StrictPhaseContraction (compensatedChar (levyDensityDiff a₁ r₁ a₂ r₂ c)) := by
  have hn := fun v hv ↦ (hD v hv).le
  have htail := strictPhaseContraction_compensatedChar (integrable_levyTailDensity ha₁ ha₂ hc r₁ r₂).integrableOn
    (integrable_mul_levyTailDensity ha₁ ha₂ hc r₁ r₂).integrableOn
    (fun v _ ↦ levyTailDensity_nonneg hn v) (fun _ hv ↦ levyTailDensity_pos hD hv)
  have hfront := phaseContraction_levyFront ha₁ ha₂ hc hn
  have hfactor : compensatedChar (levyDensityDiff a₁ r₁ a₂ r₂ c) =
      compensatedChar (levyTailDensity a₁ r₁ a₂ r₂ c) * compensatedChar (levyFrontDensity a₁ r₁ a₂ r₂ c) := by
    funext z
    rw [Pi.mul_apply, compensatedChar_eq_exp_integral (fun v hv ↦ tailDensity_vanish hv),
      compensatedChar_eq_exp_integral (fun v hv ↦ frontDensity_vanish hv)]
    unfold compensatedChar
    rw [integral_levyPhase_mul_densityDiff_eq_front_add_tail ha₁ ha₂ hc, Complex.exp_add, mul_comm]
  rw [hfactor]
  exact htail.mul hfront

end Fujii
