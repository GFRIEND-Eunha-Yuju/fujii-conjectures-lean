import Fujii.SharpnessCountBranches
import Fujii.SharpnessCountRectangle
import Fujii.SharpnessTopEdge
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Count the change of argument on each segment in the adaptive midpoint subdivision.
The order of the vertices in each endpoint ratio agrees with `tip_arg_increment`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Complex Set MeasureTheory
open scoped ComplexConjugate
namespace Fujii.SharpnessZeroCount

def betaTop (x : ℝ) := chi4.LFunction (vertical x 1127)

attribute [local irreducible] DirichletCharacter.LFunction logDeriv

/-- This is the single scalar enclosure tested at a leaf of the subdivision. -/
def DiskOK (u v : ℝ) : Prop := 2048 * |u-v| / 2 < ‖betaTop ((u+v)/2)‖

private lemma source_window {u v x : ℝ} (hu : u ∈ Icc (1/2:ℝ) 2) (hv : v ∈ Icc (1/2:ℝ) 2)
    (hx : x ∈ uIcc u v) : x ∈ Icc (1/2:ℝ) 2 :=
  ⟨(le_min hu.1 hv.1).trans hx.1, hx.2.trans (max_le hu.2 hv.2)⟩

private lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl; simp only [zero_re, lt_self_iff_false] at hz

/-- Dividing by the actual midpoint value sends the entire oriented segment into the open
right half-plane. Only the midpoint modulus enters the certificate. -/
theorem segment_ratio_re_pos {u v x : ℝ} (hu : u ∈ Icc (1/2:ℝ) 2) (hv : v ∈ Icc (1/2:ℝ) 2)
    (hd : DiskOK u v) (hx : x ∈ uIcc u v) : 0 < (betaTop x / betaTop ((u+v)/2)).re := by
  let c := betaTop ((u+v)/2)
  have hb : ‖betaTop x - c‖ ≤ 2048 * |u-v| / 2 := SharpnessTopEdge.midpoint_disk hu hv hx
  have h : ‖betaTop x - c‖ < ‖c‖ := hb.trans_lt hd
  have hc := (norm_pos_iff.mp ((norm_nonneg _).trans_lt h) : c ≠ 0)
  have he : betaTop x / c - 1 = (betaTop x - c) / c := by rw [sub_div, div_self hc]
  have h1 : ‖betaTop x / c - 1‖ < 1 := by
    rw [he, norm_div, div_lt_one (norm_pos_iff.mpr hc)]; exact h
  have h2 := Complex.re_le_norm (-(betaTop x / c - 1))
  rw [Complex.neg_re, sub_re, one_re, norm_neg] at h2
  change 0 < (betaTop x / c).re; linarith only [h1, h2]

/-- An ordinary logarithm for the completion wherever the rotated beta value has positive real part. -/
def edgeLog (c s : ℂ) := completionLog s + Complex.log (chi4.LFunction s / c)

private lemma rotated_nonzero {b c : ℂ} (h : 0 < (b/c).re) : b ≠ 0 ∧ c ≠ 0 :=
  div_ne_zero_iff.mp (ne_zero_of_re_pos h)

lemma edgeLog_deriv {c s : ℂ} (hs : 0 < s.re) (h : 0 < (chi4.LFunction s / c).re) :
    HasDerivAt (edgeLog c) (completionSlope s) s := by
  obtain ⟨hb,hc⟩ := rotated_nonzero h
  have hL := (Complex.hasDerivAt_log (show chi4.LFunction s / c ∈ Complex.slitPlane from Or.inl h)).comp s
    ((analyticAt_beta s).differentiableAt.hasDerivAt.div_const c)
  have hId : (chi4.LFunction s / c)⁻¹ * (deriv chi4.LFunction s / c) = logDeriv chi4.LFunction s := by
    rw [logDeriv_apply]; field_simp [hb,hc]
  rw [completionSlope, completion_slope_split hs hb, ← hId]
  exact (completionLog_analytic hs).differentiableAt.hasDerivAt.add hL

lemma slope_integrable_horizontal {u v t : ℝ}
    (h : ∀ x ∈ uIcc u v, betaCompletion (vertical x t) ≠ 0) :
    IntervalIntegrable (fun x ↦ completionSlope (vertical x t)) volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hline : ContinuousAt (fun p : ℝ ↦ vertical p t) x := Complex.continuous_ofReal.continuousAt.add continuousAt_const
  exact ((slope_analytic (h x hx)).continuousAt.comp (f := fun p : ℝ ↦ vertical p t) hline).continuousWithinAt

private lemma h_edgeLog {u v t : ℝ} {c : ℂ}
    (hp : ∀ x ∈ uIcc u v, 0 < x)
    (hr : ∀ x ∈ uIcc u v, 0 < (chi4.LFunction (vertical x t) / c).re) :
    HIntegral completionSlope u v t = edgeLog c (vertical v t) - edgeLog c (vertical u t) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ edgeLog c (vertical x t))
    (f' := fun x ↦ completionSlope (vertical x t))
  · intro x hx
    have hf := edgeLog_deriv (s := vertical x t) (by simpa only [vertical_re] using hp x hx) (hr x hx)
    have hl : HasDerivAt (fun z : ℂ ↦ z + (t:ℂ) * I) 1 (x:ℂ) := (hasDerivAt_id' _).add_const _
    have hcomp := (hf.comp (x:ℂ) (h := fun z : ℂ ↦ z + t * I) hl).comp_ofReal
    simpa only [vertical, Function.comp_def, mul_one] using hcomp
  · apply slope_integrable_horizontal
    intro x hx
    rw [completion_factor (s := vertical x t) (by simpa only [vertical_re] using hp x hx)]
    exact mul_ne_zero (Complex.exp_ne_zero _) (rotated_nonzero (b := chi4.LFunction (vertical x t)) (c := c) (hr x hx)).1

/-- Two values in the same rotated right half-plane have a principal endpoint increment.
Both principal angles after rotation lie strictly between `-π/2` and `π/2`. -/
theorem rotated_log_increment {a b c : ℂ} (ha : 0 < (a/c).re) (hb : 0 < (b/c).re) :
    (Complex.log (b/c) - Complex.log (a/c)).im = (b/a).arg := by
  let d := Complex.log (b/c) - Complex.log (a/c)
  have h1 := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl ha)
  have h2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have h3 := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hb)
  have h4 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have hdi : d.im = (b/c).arg - (a/c).arg := by simp only [d, sub_im, Complex.log_im]
  have hexp : Complex.exp d = b/a := by
    change Complex.exp (Complex.log (b/c) - Complex.log (a/c)) = b/a
    rw [Complex.exp_sub, Complex.exp_log (ne_zero_of_re_pos hb),
      Complex.exp_log (ne_zero_of_re_pos ha)]
    field_simp [(rotated_nonzero ha).1, (rotated_nonzero ha).2]
  have hh : Complex.log (b/a) = d := by
    rw [← hexp]; exact Complex.log_exp (by linarith only [hdi,h3,h2]) (by linarith only [hdi,h1,h4])
  simpa only [Complex.log_im] using (congrArg Complex.im hh).symm

/-- The imaginary part of the oriented completed logarithmic derivative over a leaf. -/
theorem segment_phase {u v : ℝ} (hu : u ∈ Icc (1/2:ℝ) 2) (hv : v ∈ Icc (1/2:ℝ) 2)
    (hd : DiskOK u v) :
    (HIntegral completionSlope u v 1127).im = (completionLog (vertical v 1127)).im -
      (completionLog (vertical u 1127)).im + (betaTop v / betaTop u).arg := by
  have hr := fun (x : ℝ) (hx : x ∈ uIcc u v) ↦ @segment_ratio_re_pos u v x hu hv hd hx
  have hδ := @rotated_log_increment (betaTop u) (betaTop v) (betaTop ((u+v)/2))
    (hr u left_mem_uIcc) (hr v right_mem_uIcc)
  simp only [betaTop] at hr
  have he := h_edgeLog (u := u) (v := v) (t := 1127) (c := chi4.LFunction (vertical ((u+v)/2) 1127))
    (fun x hx ↦ lt_of_lt_of_le (by norm_num : 0 < (1/2:ℝ)) (source_window hu hv hx).1) hr
  rw [he]; simp only [edgeLog, sub_im, add_im]
  simp only [sub_im] at hδ
  change _ = _ + (betaTop v / betaTop u).arg
  dsimp only [betaTop] at hδ ⊢; linarith only [hδ]

/-- The tree records the bisections made by the source algorithm. Its definition forces exact
midpoints, the common joining vertex, and the traversal from `u` towards `v`. -/
inductive TopPartition where
  | leaf
  | split (first second : TopPartition)
  deriving Repr

namespace TopPartition

def Valid : TopPartition → ℝ → ℝ → Prop
  | .leaf, u, v => DiskOK u v
  | .split l r, u, v => l.Valid u ((u+v)/2) ∧ r.Valid ((u+v)/2) v

def argSum : TopPartition → ℝ → ℝ → ℝ
  | .leaf, u, v => (betaTop v / betaTop u).arg
  | .split l r, u, v => l.argSum u ((u+v)/2) + r.argSum ((u+v)/2) v

private lemma mid_window {u v : ℝ} (hu : u ∈ Icc (1/2:ℝ) 2) (hv : v ∈ Icc (1/2:ℝ) 2) :
    (u+v)/2 ∈ Icc (1/2:ℝ) 2 := ⟨by linarith [hu.1,hv.1], by linarith [hu.2,hv.2]⟩

/-- The same leaves cover every point of the half-edge, including both end vertices. -/
theorem nonzero (p : TopPartition) {u v : ℝ} (hu : u ∈ Icc (1/2:ℝ) 2) (hv : v ∈ Icc (1/2:ℝ) 2)
    (h : p.Valid u v) : ∀ x ∈ uIcc u v, betaCompletion (vertical x 1127) ≠ 0 := by
  induction p generalizing u v with
  | leaf =>
    intro x hx
    have hr := segment_ratio_re_pos (u := u) (v := v) (x := x) hu hv h hx
    have hb := (@rotated_nonzero (betaTop x) (betaTop ((u+v)/2)) hr).1
    simp only [betaTop] at hb
    have hp : 0 < (vertical x 1127).re := by rw [vertical_re]; linarith only [(source_window hu hv hx).1]
    rw [completion_factor hp]; exact mul_ne_zero (Complex.exp_ne_zero _) hb
  | split l r il ir =>
    intro x hx
    have hx' : x ∈ uIcc u ((u+v)/2) ∨ x ∈ uIcc ((u+v)/2) v := by
      rcases le_total u v with huv | hvu
      · rw [uIcc_of_le huv] at hx
        rw [uIcc_of_le (by linarith : u ≤ (u+v)/2), uIcc_of_le (by linarith : (u+v)/2 ≤ v)]
        exact (le_total x ((u+v)/2)).imp (fun hh ↦ ⟨hx.1,hh⟩) (fun hh ↦ ⟨hh,hx.2⟩)
      · rw [uIcc_of_ge hvu] at hx
        rw [uIcc_of_ge (by linarith : (u+v)/2 ≤ u), uIcc_of_ge (by linarith : v ≤ (u+v)/2)]
        exact (le_total ((u+v)/2) x).imp (fun hh ↦ ⟨hh,hx.2⟩) (fun hh ↦ ⟨hx.1,hh⟩)
    exact hx'.elim (il hu (mid_window hu hv) h.1 x) (ir (mid_window hu hv) hv h.2 x)

/-- The archimedean corner terms telescope while the principal beta increments add. -/
theorem phase (p : TopPartition) {u v : ℝ} (hu : u ∈ Icc (1/2:ℝ) 2) (hv : v ∈ Icc (1/2:ℝ) 2)
    (h : p.Valid u v) : (HIntegral completionSlope u v 1127).im = (completionLog (vertical v 1127)).im -
      (completionLog (vertical u 1127)).im + p.argSum u v := by
  induction p generalizing u v with
  | leaf => exact segment_phase hu hv h
  | split l r il ir =>
    have hm := mid_window hu hv
    have hl := il hu hm h.1
    have hr := ir hm hv h.2
    have he : HIntegral completionSlope u ((u+v)/2) 1127 + HIntegral completionSlope ((u+v)/2) v 1127 =
        HIntegral completionSlope u v 1127 := intervalIntegral.integral_add_adjacent_intervals
      (slope_integrable_horizontal (l.nonzero hu hm h.1)) (slope_integrable_horizontal (r.nonzero hm hv h.2))
    rw [← he, add_im, hl, hr]; dsimp only [argSum]; ring

end TopPartition
end Fujii.SharpnessZeroCount
