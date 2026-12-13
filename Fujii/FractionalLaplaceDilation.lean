import Fujii.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Positive averages of dilations preserve complete monotonicity on `(0,∞)`.
The signed derivatives of each dilate decrease. Their secant bound on `[d/2,d]`
gives an integrable majorant for the next order, uniformly on `[d,∞)`. -/
noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace Fujii

private lemma cm_iterated_hasDerivAt {f : ℝ → ℝ} (hf : CompletelyMonotone f)
    (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
  have h : DifferentiableOn ℝ (iteratedDeriv j f) (Ioi 0) :=
    (hf.1.differentiableOn_iteratedDerivWithin (ENat.natCast_lt_of_coe_top_le_withTop le_rfl j)
      isOpen_Ioi.uniqueDiffOn).congr
      (fun y hy => (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).symm)
  rw [iteratedDeriv_succ]
  exact ((h x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt

private def dilateMoment (f w k : ℝ → ℝ) (j : ℕ) (x u : ℝ) : ℝ :=
  (w u * k u ^ j) * ((-1 : ℝ)^j * iteratedDeriv j f (k u * x))

private lemma dilateMoment_nonneg {f w k : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hw : ∀ u, 0 ≤ w u) (hk : ∀ u, 0 < k u) (j : ℕ) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    0 ≤ dilateMoment f w k j x u :=
  mul_nonneg (mul_nonneg (hw u) (pow_nonneg (hk u).le j)) (hf.2 j _ (mul_pos (hk u) hx))

private lemma dilateMoment_hasDerivAt {f w k : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hk : ∀ u, 0 < k u) (j : ℕ) {x : ℝ} (hx : 0 < x) (u : ℝ) :
    HasDerivAt (fun y => dilateMoment f w k j y u) (-dilateMoment f w k (j+1) x u) x := by
  have h := (cm_iterated_hasDerivAt hf j (mul_pos (hk u) hx)).comp x ((hasDerivAt_id x).const_mul (k u))
  convert (h.const_mul ((-1 : ℝ)^j)).const_mul (w u * k u^j) using 1
  · rfl
  · simp only [dilateMoment, pow_succ]; ring

private lemma dilateMoment_measurable {μ : Measure ℝ} {f w k : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hw : Continuous w) (hk : Continuous k) (hkpos : ∀ u, 0 < k u) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    AEStronglyMeasurable (dilateMoment f w k j x) μ := by
  have h : Continuous (fun u => iteratedDeriv j f (k u * x)) := continuous_iff_continuousAt.mpr
    fun u => (cm_iterated_hasDerivAt hf j (mul_pos (hkpos u) hx)).continuousAt.comp (f := fun v : ℝ => k v * x)
      (hk.mul (continuous_const (y := x))).continuousAt
  exact ((hw.mul (hk.pow j)).mul (continuous_const.mul h)).aestronglyMeasurable

private lemma dilateMoment_antitone {f w k : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hw : ∀ u, 0 ≤ w u) (hk : ∀ u, 0 < k u) (j : ℕ) (u : ℝ) :
    AntitoneOn (fun x => dilateMoment f w k j x u) (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun _ hx => (dilateMoment_hasDerivAt hf hk j hx u).continuousAt.continuousWithinAt)
    (fun _ hx => (dilateMoment_hasDerivAt hf hk j (interior_subset hx) u).hasDerivWithinAt)
    (fun _ hx => neg_nonpos.mpr (dilateMoment_nonneg hf hw hk (j+1) (interior_subset hx) u))

/-- A secant bound uniform in both the weight and the dilation factor. -/
private lemma dilateMoment_succ_bound {f w k : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hw : ∀ u, 0 ≤ w u) (hk : ∀ u, 0 < k u) (j : ℕ) {d x : ℝ}
    (hd : 0 < d) (hdx : d ≤ x) (u : ℝ) :
    ‖dilateMoment f w k (j+1) x u‖ ≤ (2/d) * dilateMoment f w k j (d/2) u := by
  let F := fun y => dilateMoment f w k j y u
  let G := fun y => dilateMoment f w k (j+1) y u
  have hder {y : ℝ} (hy : 0 < y) : HasDerivAt F (-G y) y := dilateMoment_hasDerivAt hf hk j hy u
  obtain ⟨c,hc,hs⟩ := exists_hasDerivAt_eq_slope F (fun y => -G y) (half_lt_self hd)
    (fun y hy => (hder ((half_pos hd).trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hder ((half_pos hd).trans hy.1))
  have hg : G x ≤ G c := dilateMoment_antitone hf hw hk (j+1) u ((half_pos hd).trans hc.1)
    (hd.trans_le hdx) (hc.2.le.trans hdx)
  rw [Real.norm_of_nonneg (dilateMoment_nonneg hf hw hk (j+1) (hd.trans_le hdx) u)]
  apply hg.trans
  change G c ≤ (2/d)*F (d/2)
  rw [show 2/d * F (d/2) = F (d/2) / (d/2) by ring, le_div_iff₀ (half_pos hd)]
  have hsec := (eq_div_iff (sub_pos.mpr (half_lt_self hd)).ne').mp hs
  have hF : 0 ≤ F d := dilateMoment_nonneg hf hw hk j hd u
  linarith

private lemma dilateMoment_integrable {μ : Measure ℝ} {f w k : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hw : Continuous w) (hk : Continuous k) (hwpos : ∀ u, 0 ≤ w u) (hkpos : ∀ u, 0 < k u)
    (hbase : ∀ x > 0, Integrable (fun u => w u * f (k u * x)) μ) (j : ℕ) :
    ∀ x > 0, Integrable (dilateMoment f w k j x) μ := by
  induction j with
  | zero =>
    intro x hx
    change Integrable (fun u => (w u * k u ^ 0) * ((-1:ℝ)^0 * iteratedDeriv 0 f (k u * x))) μ
    simpa only [pow_zero, mul_one, one_mul, iteratedDeriv_zero] using hbase x hx
  | succ j ih =>
    intro x hx
    apply ((ih (x/2) (half_pos hx)).const_mul (2/x)).mono' (dilateMoment_measurable hf hw hk hkpos (j+1) hx)
    exact .of_forall fun u => dilateMoment_succ_bound hf hwpos hkpos j hx le_rfl u

private lemma integral_dilateMoment_hasDerivAt {μ : Measure ℝ} {f w k : ℝ → ℝ} (hf : CompletelyMonotone f)
    (hw : Continuous w) (hk : Continuous k) (hwpos : ∀ u, 0 ≤ w u) (hkpos : ∀ u, 0 < k u)
    (hbase : ∀ x > 0, Integrable (fun u => w u * f (k u * x)) μ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∫ u, dilateMoment f w k j y u ∂μ) (-(∫ u, dilateMoment f w k (j+1) x u ∂μ)) x := by
  have hi := dilateMoment_integrable hf hw hk hwpos hkpos hbase j
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := dilateMoment f w k j)
    (F' := fun y u => -dilateMoment f w k (j+1) y u) (Ioi_mem_nhds (half_lt_self hx))
    (by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact dilateMoment_measurable hf hw hk hkpos j hy)
    (hi x hx) (dilateMoment_measurable hf hw hk hkpos (j+1) hx).neg
    (.of_forall fun u y hy => by
      rw [norm_neg]
      exact dilateMoment_succ_bound hf hwpos hkpos j (half_pos hx) (le_of_lt hy) u)
    ((hi ((x/2)/2) (half_pos (half_pos hx))).const_mul (2/(x/2)))
    (.of_forall fun u y hy => dilateMoment_hasDerivAt hf hkpos j ((half_pos hx).trans hy) u)
  simpa only [integral_neg] using h.2

/-- A positive integral of dilations of a completely monotone function is completely monotone
whenever the defining integral is absolutely convergent at every positive scale. -/
theorem completelyMonotone_of_dilationAverage {μ : Measure ℝ} {f g w k : ℝ → ℝ}
    (hf : CompletelyMonotone f) (hw : Continuous w) (hk : Continuous k)
    (hwpos : ∀ u, 0 ≤ w u) (hkpos : ∀ u, 0 < k u)
    (hbase : ∀ x > 0, Integrable (fun u => w u * f (k u * x)) μ)
    (havg : ∀ x > 0, g x = ∫ u, w u * f (k u * x) ∂μ) : CompletelyMonotone g := by
  let M := fun j x => ∫ u, dilateMoment f w k j x u ∂μ
  have hd (j : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (M j) (-M (j+1) x) x :=
    integral_dilateMoment_hasDerivAt hf hw hk hwpos hkpos hbase j hx
  have hiter (j : ℕ) : ∀ x > 0, iteratedDeriv j g x = (-1:ℝ)^j * M j x := by
    induction j with
    | zero =>
      intro x hx
      simpa only [iteratedDeriv_zero, M, dilateMoment, pow_zero, mul_one, one_mul] using havg x hx
    | succ j ih =>
      intro x hx
      have he : iteratedDeriv j g =ᶠ[𝓝 x] (fun y => (-1:ℝ)^j * M j y) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using ih y hy
      rw [iteratedDeriv_succ, he.deriv_eq, ((hd j hx).const_mul ((-1:ℝ)^j)).deriv, pow_succ]
      ring
  constructor
  · apply contDiffOn_of_differentiableOn_deriv
    intro j _ x hx
    have he : iteratedDerivWithin j g (Ioi 0) =ᶠ[𝓝 x] (fun y => (-1:ℝ)^j * M j y) := by
      filter_upwards [Ioi_mem_nhds (show 0 < x from hx)] with y hy
      exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hy).trans (hiter j y hy)
    exact (((hd j hx).const_mul ((-1:ℝ)^j)).congr_of_eventuallyEq he).differentiableAt.differentiableWithinAt
  · intro j x hx
    rw [hiter j x hx, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    exact integral_nonneg (fun u => dilateMoment_nonneg hf hwpos hkpos j hx u)

end Fujii
