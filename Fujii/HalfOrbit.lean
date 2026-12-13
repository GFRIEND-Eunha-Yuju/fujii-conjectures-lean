import Fujii.SmallOrder
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! Every half of the real beta-zero orbit is dense in the compact phase group.
Consequently a backward translate of each point at the critical maximum has smaller value. -/
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ComplexConjugate
namespace Fujii

@[simp] lemma betaPhaseOrbit_zero : betaPhaseOrbit 0 = 1 := by
  ext z : 1
  simp [betaPhaseOrbit]

@[simp] lemma betaPhaseOrbit_neg (t : ℝ) : betaPhaseOrbit (-t) = (betaPhaseOrbit t)⁻¹ := by
  ext z : 1
  simp [betaPhaseOrbit]

lemma betaPhaseOrbit_add (s t : ℝ) : betaPhaseOrbit (s+t) = betaPhaseOrbit s * betaPhaseOrbit t := by
  ext z : 1
  simp [betaPhaseOrbit, mul_add, Circle.exp_add]

lemma betaPhaseOrbit_natCast_mul (n : ℕ) (t : ℝ) : betaPhaseOrbit ((n:ℝ)*t) = betaPhaseOrbit t ^ n := by
  ext z : 1
  change Circle.exp (z.val.im * ((n:ℝ)*t)) = Circle.exp (z.val.im*t) ^ n
  rw [mul_left_comm, Circle.exp_natCast_mul]

lemma continuous_betaPhaseOrbit : Continuous betaPhaseOrbit := by
  apply continuous_pi
  intro z
  exact Circle.exp.continuous.comp (continuous_const.mul continuous_id)

lemma betaPhaseOrbit_mem_group (t : ℝ) : betaPhaseOrbit t ∈ betaPhaseGroup :=
  subset_closure (mem_range_self t)

/-- Scaling the nonnegative half-line by any nonzero real number leaves its phase closure
unchanged. This includes both the forward and the backward half-orbit. -/
theorem closure_betaPhaseOrbit_ray {d : ℝ} (hd : d ≠ 0) :
    closure ((fun t : ℝ ↦ betaPhaseOrbit (d*t)) '' Ici 0) = betaOrbitClosure := by
  let A := (fun t : ℝ ↦ betaPhaseOrbit (d*t)) '' Ici 0
  apply le_antisymm (closure_mono (by rintro _ ⟨t,_,rfl⟩; exact mem_range_self _))
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨y,rfl⟩
  by_cases h : 0 ≤ y / d
  · exact subset_closure ⟨y/d, h, by field_simp⟩
  · have hp : 0 ≤ -y/d := by simpa only [neg_div] using (neg_nonneg.mpr (le_of_not_ge h))
    let x := betaPhaseOrbit (-y)
    have he : betaPhaseOrbit y = x ^ (-1 : ℤ) := by simp [x]
    have hs : range (x ^ · : ℕ → BetaPhaseSpace) ⊆ A := by
      rintro _ ⟨n,rfl⟩
      refine ⟨(n:ℝ)*(-y/d), mul_nonneg (Nat.cast_nonneg _) hp, ?_⟩
      change betaPhaseOrbit (d*((n:ℝ)*(-y/d))) = x ^ n
      rw [show d*((n:ℝ)*(-y/d)) = (n:ℝ)*(-y) by field_simp]
      exact betaPhaseOrbit_natCast_mul n _
    apply closure_mono hs
    rw [← closure_range_zpow_eq_pow, he]
    exact subset_closure (mem_range_self _)

lemma phaseProfile_le_peak (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (u : BetaPhaseGroup) : phaseProfile a r u.val ≤ normalizedRaceSup a r := by
  obtain ⟨v,hv,he,hm⟩ := normalizedRaceSup_attained hRH ha hr
  exact (hm _ u.property).trans_eq he

/-- If the central maximum is zero then the Haar mean gives a genuinely negative phase. -/
lemma exists_negative_phase (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ v : BetaPhaseGroup, phaseProfile a r v.val < 0 := by
  by_contra! h
  have hm := integral_nonneg (μ := betaPhaseMeasure) h
  rw [phaseProfile_mean hRH ha hr] at hm
  norm_num at hm

/-- A continuous function which is bounded below on an entire translated backward
ray has the same lower bound everywhere on the actual compact phase group. -/
theorem le_of_le_on_backward_ray {f : BetaPhaseSpace → ℝ} (hf : Continuous f)
    (u : BetaPhaseGroup) {b : ℝ} (hb : ∀ t ≥ (0:ℝ), b ≤ f (u.val * betaPhaseOrbit (-t)))
    (w : BetaPhaseGroup) : b ≤ f w.val := by
  have hg : u.val⁻¹ * w.val ∈ closure ((fun t : ℝ ↦ betaPhaseOrbit ((-1)*t)) '' Ici 0) := by
    rw [closure_betaPhaseOrbit_ray (by norm_num : (-1:ℝ) ≠ 0)]
    exact betaPhaseGroup.mul_mem (betaPhaseGroup.inv_mem u.property) w.property
  have hv := le_on_closure (f := fun _ : BetaPhaseSpace ↦ b)
    (g := fun v : BetaPhaseSpace ↦ f (u.val*v)) (s := (fun t : ℝ ↦ betaPhaseOrbit ((-1)*t)) '' Ici 0)
    (by rintro _ ⟨t,ht,rfl⟩; simpa only [neg_one_mul] using hb t ht)
    continuousOn_const (hf.comp (continuous_const.mul continuous_id)).continuousOn hg
  simpa using hv

/-- At a phase realizing a vanishing profile, some strictly backward translate has
negative value. All zero ordinates are translated by the same real number. -/
theorem negative_backward_translate_of_zero (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (u : BetaPhaseGroup) (hu : phaseProfile a r u.val = 0) :
    ∃ t > 0, phaseProfile a r (u.val * betaPhaseOrbit (-t)) < 0 := by
  by_contra! h
  have hall (t : ℝ) (ht : 0 ≤ t) : 0 ≤ phaseProfile a r (u.val * betaPhaseOrbit (-t)) := by
    rcases ht.eq_or_lt with he|hp
    · subst t; simpa using hu.ge
    · exact h t hp
  obtain ⟨w,hw⟩ := exists_negative_phase hRH ha hr
  exact hw.not_ge (le_of_le_on_backward_ray (continuous_phaseProfile_at_params hRH ha hr) u hall w)

end Fujii
