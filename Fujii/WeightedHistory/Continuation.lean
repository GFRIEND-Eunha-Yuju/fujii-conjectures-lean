import Fujii.WeightedHistory.Euler
import Fujii.LandauConverseLaplace
import Fujii.BetaPositive
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Landau continuation for the derivative of beta's Euler product. Unlike the
unweighted transform, the prime part gives a logarithmic **derivative**. We continue
an identity with denominators cleared, then use orders of zeros to rule out zeros. -/
noncomputable section
open Complex Set MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Fujii.WeightedHistory
open Landau

private lemma near_re {b : ℝ} {s : ℂ} (h : b < s.re) : ∀ᶠ z in 𝓝 s, b < z.re :=
  continuous_re.continuousAt.eventually (eventually_gt_nhds h)

private lemma gamma_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Gamma s := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [near_re hs] with z hz
  apply differentiableAt_Gamma
  intro n h; rw [h, neg_re, natCast_re] at hz; linarith [Nat.cast_nonneg (α := ℝ) n]

private def odeCoeff (ν μ : Measure ℝ) (s : ℂ) : ℂ := deriv eulerRemainder s -
  (complexMGF Real.log ν s - complexMGF Real.log μ s) / Gamma s ^ 2

private lemma ode_analytic {ν μ : Measure ℝ} {s : ℂ} (hs : (1:ℝ)/2 < s.re)
    (hν : s.re ∈ interior (integrableExpSet Real.log ν))
    (hμ : s.re ∈ interior (integrableExpSet Real.log μ)) : AnalyticAt ℂ (odeCoeff ν μ) s :=
  (eulerRemainder_analyticAt hs).deriv.sub (((analyticAt_complexMGF hν).sub
    (analyticAt_complexMGF hμ)).div ((gamma_analytic (by linarith)).pow 2)
      (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (by linarith))))

/-- A holomorphic coefficient in β' = β Q is incompatible with a zero of finite order. -/
private lemma nonzero_of_ode {s : ℂ} {Q : ℂ → ℂ} (hQ : AnalyticAt ℂ Q s)
    (h : deriv chi4.LFunction =ᶠ[𝓝 s] chi4.LFunction * Q) : chi4.LFunction s ≠ 0 := by
  intro hz
  have hβ := analyticAt_beta s
  have hle : analyticOrderAt chi4.LFunction s ≤ analyticOrderAt (deriv chi4.LFunction) s := by
    rw [analyticOrderAt_congr h, analyticOrderAt_mul hβ hQ]; exact le_self_add
  cases horder : analyticOrderAt chi4.LFunction s with
  | top => exact beta_order_finite s horder
  | coe m =>
    cases m with
    | zero => exact (hβ.analyticOrderAt_ne_zero.mpr hz) horder
    | succ n =>
      have hc : analyticOrderAt chi4.LFunction s = n+1 := by exact_mod_cast horder
      rw [analyticOrderAt_deriv_of_pos hβ hc, hc] at hle
      exact (show ¬ ((n:ℕ∞)+1 ≤ n) by exact_mod_cast Nat.not_succ_le_self n) hle

/-- The signed transform is initially known only for Re s > 1. The entire positive
part and a positive negative-part measure force the true beta function to be zero-free
on Re s > 1/2. Neither RH nor a zero-free hypothesis occurs in the input. -/
theorem beta_ne_zero_of_weighted_measures {ν μ : Measure ℝ}
    (hν : ∀ x : ℝ, x ∈ integrableExpSet Real.log ν)
    (hF : ∀ s : ℂ, 1 < s.re → s.re ∈ integrableExpSet Real.log μ ∧
      complexMGF Real.log ν s - complexMGF Real.log μ s = Gamma s ^ 2 * series s) :
    ∀ s : ℂ, 1/2 < s.re → chi4.LFunction s ≠ 0 := by
  have hInt (x : ℝ) : x ∈ interior (integrableExpSet Real.log ν) := by
    rw [Set.eq_univ_of_forall hν, interior_univ]; trivial
  let S := integrableExpSet Real.log μ
  let E : Set ℝ := insert (1/2) Sᶜ
  let a := sSup E
  have hmem : (1/2 : ℝ) ∈ E := mem_insert _ _
  have hE : E.Nonempty := ⟨_,hmem⟩
  have h1 : ∀ x ∈ E, x ≤ 1 := by
    intro x hx; rcases mem_insert_iff.mp hx with he | hn
    · rw [he]; norm_num
    · exact le_of_not_gt fun hx ↦ hn (hF (x:ℂ) hx).1
  have ha : 1/2 ≤ a := le_csSup ⟨1,h1⟩ hmem
  have ha' : a ≤ 1 := csSup_le hE h1
  have hi : Ioi a ⊆ interior S := by
    apply interior_maximal _ isOpen_Ioi
    intro x (hx : a < x); by_contra hn
    exact hx.not_ge (le_csSup ⟨1,h1⟩ (mem_insert_of_mem _ hn))
  have hβ : EqOn (deriv chi4.LFunction) (chi4.LFunction * odeCoeff ν μ) {z : ℂ | a < z.re} := by
    have hA : AnalyticOnNhd ℂ (deriv chi4.LFunction) {z : ℂ | a < z.re} := fun z _ ↦ (analyticAt_beta z).deriv
    apply hA.eqOn_of_preconnected_of_eventuallyEq (fun z hz ↦ (analyticAt_beta z).mul
      (ode_analytic (ha.trans_lt hz) (hInt _) (hi hz))) (convex_halfSpace_re_gt a).isPreconnected
      (z₀ := 2) (by change a < (2:ℂ).re; norm_num; linarith)
    filter_upwards [near_re (by norm_num : 1 < (2:ℂ).re)] with z hz
    change _ = chi4.LFunction z * (deriv eulerRemainder z - _ / _)
    rw [(hF z hz).2, mul_div_cancel_left₀ _ (pow_ne_zero _ (Gamma_ne_zero_of_re_pos (zero_lt_one.trans hz)))]
    exact beta_deriv_eq_weighted hz
  have hab : a = 1/2 := by
    apply le_antisymm _ ha; by_contra! hh
    let g (s : ℂ) := complexMGF Real.log ν s + Gamma s ^ 2 *
      (deriv chi4.LFunction s / chi4.LFunction s - deriv eulerRemainder s)
    have br (x : ℝ) (hx : 0 < x) : chi4.LFunction (x:ℂ) ≠ 0 := by
      intro he; have hp := beta_re_pos_of_real_pos hx; rw [he, zero_re] at hp; exact lt_irrefl _ hp
    have hg : AnalyticAt ℂ g a := (analyticAt_complexMGF (hInt a)).add
      (((gamma_analytic (s := (a:ℂ)) (by change 0 < a; linarith)).pow 2).mul
        (((analyticAt_beta a).deriv.div (analyticAt_beta a) (br a (by linarith))).sub
          (eulerRemainder_analyticAt (s := (a:ℂ)) hh).deriv))
    have hgF : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x:ℂ)] complexMGF Real.log μ := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : a < x)
      filter_upwards [near_re (s := (x:ℂ)) hx,
        (analyticAt_beta x).continuousAt.eventually_ne (br x (by linarith))] with z hz hbz
      have hd := hβ hz
      change deriv chi4.LFunction z = chi4.LFunction z * (deriv eulerRemainder z -
        (complexMGF Real.log ν z - complexMGF Real.log μ z) / Gamma z ^ 2) at hd
      dsimp only [g]; rw [hd, mul_div_cancel_left₀ _ hbz]
      field_simp [Gamma_ne_zero_of_re_pos (by linarith : 0 < z.re)]; ring
    obtain ⟨b,hb,hbS⟩ := extend_past_abscissa Real.measurable_log hi hg hgF
    have hu : a ≤ max (1/2) b := by
      apply csSup_le hE
      intro x hx; rcases mem_insert_iff.mp hx with he | hn
      · rw [he]; exact le_max_left _ _
      · exact (le_of_not_gt fun h ↦ hn (hbS h)).trans (le_max_right _ _)
    exact (max_lt hh hb).not_ge hu
  intro s hs
  have hz : a < s.re := hab ▸ hs
  exact nonzero_of_ode (ode_analytic hs (hInt _) (hi hz)) ((near_re hz).mono fun _ h ↦ hβ h)

end Fujii.WeightedHistory
