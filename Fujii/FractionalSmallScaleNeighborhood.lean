import Fujii.FractionalSmallScale
import Fujii.CriticalNeighborhood

/-! The small-scale neighbourhood in the proof of Theorem 3.3. A compact positive rectangle gives
one cutoff for all nearby parameter pairs. Its pullback along the critical curve
supplies the small-scale premise of the all-scale neighbourhood theorem. -/

open Set Filter
open scoped Topology

namespace Fujii

/-- Near each positive parameter pair the fractional prime race is strictly negative
throughout a common interval of sufficiently small positive scales. -/
theorem fractionalRace_neg_small_near {a₀ r₀ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ δ > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (a₀, r₀),
      ∀ X > 0, X < δ → fractionalRace p.1 p.2 X < 0 := by
  let A := Icc (a₀ / 2) (a₀ + 1)
  let R := Icc (r₀ / 2) (r₀ + 1)
  have hpos : A ×ˢ R ⊆ Ioi 0 ×ˢ Ioi 0 := fun _ hp ↦
    ⟨(half_pos ha₀).trans_le hp.1.1, (half_pos hr₀).trans_le hp.2.1⟩
  obtain ⟨δ, hδ, hneg⟩ := fractionalRace_neg_small_uniform_compact
    (P := A ×ˢ R) (isCompact_Icc.prod isCompact_Icc) hpos
  have hA : A ∈ 𝓝 a₀ := Icc_mem_nhds (half_lt_self ha₀) (lt_add_one a₀)
  have hR : R ∈ 𝓝 r₀ := Icc_mem_nhds (half_lt_self hr₀) (lt_add_one r₀)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [prod_mem_nhds hA hR] with p hp
  exact hneg p hp

/-- The precise `Ioc 0 b` small-scale interface along the critical curve.
The cutoff includes its right endpoint and is common to the whole neighbourhood. -/
theorem criticalRace_neg_near_atZero (hRH : RH4) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ b > 0, ∀ᶠ a in 𝓝 a₀, ∀ X ∈ Ioc 0 b, fractionalRace a (criticalOrder a) X < 0 := by
  have hr₀ := (criticalOrder_spec_of_strictAnti hRH ha₀ (peak_strictAnti_order hRH ha₀)).1
  obtain ⟨δ, hδ, hneg⟩ := fractionalRace_neg_small_near ha₀ hr₀
  have hc : ContinuousAt criticalOrder a₀ :=
    ((continuousOn_criticalOrder hRH) a₀ ha₀).continuousAt (Ioi_mem_nhds ha₀)
  have hcurve : Tendsto (fun a : ℝ ↦ (a, criticalOrder a)) (𝓝 a₀) (𝓝 (a₀, criticalOrder a₀)) :=
    tendsto_id.prodMk_nhds hc.tendsto
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hcurve.eventually hneg] with a ha X hX
  exact ha X hX.1 (hX.2.trans_lt (half_lt_self hδ))

/-- Strict negativity at every positive scale at one positive sharpness gives local
coincidence of the two orders on an open interval about that sharpness. -/
theorem allScaleOrder_eq_criticalOrder_near_of_neg (hRH : RH4) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hneg : ∀ X > 0, fractionalRace a₀ (criticalOrder a₀) X < 0) :
    ∃ l u : ℝ, 0 < l ∧ l < a₀ ∧ a₀ < u ∧ ∀ a ∈ Ioo l u, allScaleOrder a = criticalOrder a :=
  allScaleOrder_eq_criticalOrder_near_of_small_scales hRH ha₀ hneg (criticalRace_neg_near_atZero hRH ha₀)

/-- At the crossing, the certified finite range includes one million.  Strict
negativity of the exponential race above that cutoff suffices for local coincidence. -/
theorem allScaleOrder_eq_criticalOrder_near_alphaStar_of_large_neg (hRH : RH4)
    (hlarge : ∀ X : ℝ, (10 : ℝ)^6 < X → expRace alphaStar X < 0) :
    ∃ l u : ℝ, 0 < l ∧ l < alphaStar ∧ alphaStar < u ∧
      ∀ a ∈ Ioo l u, allScaleOrder a = criticalOrder a := by
  obtain ⟨ha, hr⟩ := alphaStar_spec hRH
  apply allScaleOrder_eq_criticalOrder_near_of_neg hRH (alphaStar_pos hRH)
  intro X hX
  rw [hr, fractionalRace_one_eq_expRace (alphaStar_pos hRH) hX]
  rcases le_or_gt X ((10 : ℝ)^6) with hle | hgt
  · exact expRace_finite_scales ha.1.le ha.2.le hX (hle.trans_eq (by norm_num))
  · exact hlarge X hgt

end Fujii
