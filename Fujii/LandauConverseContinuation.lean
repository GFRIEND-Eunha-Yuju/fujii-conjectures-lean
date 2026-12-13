import Fujii.LandauConverseLaplace
import Fujii.LandauConverseEuler
import Fujii.BetaPositive
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Landau's real-abscissa argument for the beta Euler product. The positive measure
supplies a logarithm of beta to the right of its abscissa. Positivity on the real
axis analytically continues its transform through any abscissa greater than `1/2`. -/
noncomputable section
open Complex Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Fujii.Landau

private lemma eventually_re_gt {a : ℝ} {s : ℂ} (h : a < s.re) :
    ∀ᶠ w in 𝓝 s, a < w.re := continuous_re.continuousAt.eventually (eventually_gt_nhds h)

private lemma gamma_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gamma s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [eventually_re_gt hs] with z hz
  apply differentiableAt_Gamma
  intro n h
  rw [h, neg_re, natCast_re] at hz
  linarith [Nat.cast_nonneg (α := ℝ) n]

private def betaLogCandidate (C : ℝ) (μ : Measure ℝ) (s : ℂ) :=
  C + eulerRemainder s - complexMGF Real.log μ s / Gamma s

private lemma candidate_analytic {C a : ℝ} {μ : Measure ℝ} (ha : 1/2 ≤ a)
    (hi : Ioi a ⊆ interior (integrableExpSet Real.log μ)) {s : ℂ} (hs : a < s.re) :
    AnalyticAt ℂ (betaLogCandidate C μ) s := by
  have hp : 0 < s.re := by linarith
  exact (analyticAt_const.add (eulerRemainder_analyticAt (ha.trans_lt hs))).sub
    ((analyticAt_complexMGF (hi hs)).div (gamma_analytic hp) (Gamma_ne_zero_of_re_pos hp))

private lemma candidate_im {C x : ℝ} {μ : Measure ℝ} (hx : 1/2 < x) :
    (betaLogCandidate C μ x).im = 0 := by
  rw [betaLogCandidate, complexMGF_ofReal, Gamma_ofReal, ← ofReal_div, sub_im, add_im,
    ofReal_im, eulerRemainder_im hx, ofReal_im]; ring

private lemma exp_candidate_eq_beta {C a : ℝ} {μ : Measure ℝ}
    (ha : 1/2 ≤ a) (ha' : a ≤ 1) (hi : Ioi a ⊆ interior (integrableExpSet Real.log μ))
    (hF : ∀ s : ℂ, 1 < s.re → complexMGF Real.log μ s = Gamma s * (C - primeSeries s)) :
    EqOn (fun s ↦ exp (betaLogCandidate C μ s)) chi4.LFunction {s : ℂ | a < s.re} := by
  have hE : AnalyticOnNhd ℂ (fun s ↦ exp (betaLogCandidate C μ s)) {s : ℂ | a < s.re} :=
    fun _ hs ↦ (candidate_analytic ha hi hs).cexp
  apply hE.eqOn_of_preconnected_of_eventuallyEq (fun z _ ↦ analyticAt_beta z)
    (convex_halfSpace_re_gt a).isPreconnected (z₀ := 2) (by change a < (2 : ℂ).re; norm_num; linarith)
  filter_upwards [eventually_re_gt (by norm_num : 1 < (2 : ℂ).re)] with z hz
  rw [beta_eq_exp_primeSeries hz, betaLogCandidate, hF z hz,
    mul_div_cancel_left₀ _ (Gamma_ne_zero_of_re_pos (zero_lt_one.trans hz))]
  congr 1; ring

/-- If a positive Mellin measure represents `Gamma s * (C - primeSeries s)` in its
absolute-convergence half-plane, beta has no zero anywhere to the right of `1/2`. -/
theorem beta_ne_zero_of_mellin_measure {C : ℝ} {μ : Measure ℝ}
    (hF : ∀ s : ℂ, 1 < s.re → s.re ∈ integrableExpSet Real.log μ ∧
      complexMGF Real.log μ s = Gamma s * (C - primeSeries s)) :
    ∀ s : ℂ, 1/2 < s.re → chi4.LFunction s ≠ 0 := by
  let S := integrableExpSet Real.log μ
  let E : Set ℝ := insert (1/2) Sᶜ
  let a := sSup E
  have hmem : (1/2 : ℝ) ∈ E := mem_insert _ _
  have hE : E.Nonempty := ⟨_, hmem⟩
  have h1 : ∀ x ∈ E, x ≤ 1 := by
    intro x hx
    rcases mem_insert_iff.mp hx with he | hn
    · rw [he]; norm_num
    · exact le_of_not_gt fun h ↦ hn (hF (x : ℂ) h).1
  have ha : 1/2 ≤ a := le_csSup ⟨1,h1⟩ hmem
  have ha' : a ≤ 1 := csSup_le hE h1
  have hi : Ioi a ⊆ interior S := by
    apply interior_maximal _ isOpen_Ioi
    intro x (hx : a < x)
    by_contra hn
    exact hx.not_ge (le_csSup ⟨1,h1⟩ (mem_insert_of_mem _ hn))
  have hβ := exp_candidate_eq_beta ha ha' hi (C := C) (fun s hs ↦ (hF s hs).2)
  have hab : a = 1/2 := by
    apply le_antisymm _ ha
    by_contra! hh
    let g (s : ℂ) := Gamma s * (C + eulerRemainder s - log (chi4.LFunction s))
    have hp : 0 < a := by linarith
    have hg : AnalyticAt ℂ g a := (gamma_analytic hp).mul
      ((analyticAt_const.add (eulerRemainder_analyticAt hh)).sub
        ((analyticAt_beta a).clog (Or.inl (beta_re_pos_of_real_pos hp))))
    have hgF : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x : ℂ)] complexMGF Real.log μ := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      have hc : ContinuousAt (fun z ↦ (betaLogCandidate C μ z).im) (x : ℂ) := continuous_im.continuousAt.comp (candidate_analytic (C := C) ha hi (s := (x : ℂ)) hx).continuousAt
      have him : (betaLogCandidate C μ x).im = 0 := candidate_im (ha.trans_lt hx)
      have hlo : ∀ᶠ z in 𝓝 (x : ℂ), -Real.pi < (betaLogCandidate C μ z).im :=
        hc.eventually (eventually_gt_nhds ((neg_lt_zero.mpr Real.pi_pos).trans_eq him.symm))
      have hup : ∀ᶠ z in 𝓝 (x : ℂ), (betaLogCandidate C μ z).im < Real.pi :=
        hc.eventually (eventually_lt_nhds (him.trans_lt Real.pi_pos))
      filter_upwards [hlo, hup, eventually_re_gt (s := (x:ℂ)) hx] with z hl hu hz
      change Gamma z * (C + eulerRemainder z - log (chi4.LFunction z)) = _
      rw [← hβ hz, log_exp hl hu.le, betaLogCandidate, sub_sub_cancel]
      field_simp [Gamma_ne_zero_of_re_pos (hp.trans hz)]
    obtain ⟨b,hb,hbS⟩ := extend_past_abscissa Real.measurable_log hi hg hgF
    have hu : a ≤ max (1/2) b := by
      apply csSup_le hE
      intro x hx
      rcases mem_insert_iff.mp hx with he | hn
      · rw [he]; exact le_max_left _ _
      · exact (le_of_not_gt fun h ↦ hn (hbS h)).trans (le_max_right _ _)
    exact (max_lt hh hb).not_ge hu
  intro s hs
  have hz : a < s.re := hab ▸ hs
  rw [← hβ hz]; exact exp_ne_zero _

end Fujii.Landau
