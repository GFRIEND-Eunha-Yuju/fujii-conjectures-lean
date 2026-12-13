import Fujii.CriticalUniform
import Fujii.AllScaleOrder
import Fujii.ExponentialThreshold
import Fujii.FiniteScales

/-! Local comparison of the two thresholds in the proof of Theorem 3.3. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Fujii

/-- On a compact set of positive scales, strict negativity along the critical curve
persists in one neighbourhood of the sharpness. -/
theorem criticalRace_neg_near_on_compact (hRH : RH4) {a₀ : ℝ} (ha₀ : 0 < a₀)
    {J : Set ℝ} (hJ : IsCompact J) (hJpos : J ⊆ Ioi 0)
    (hneg : ∀ X ∈ J, fractionalRace a₀ (criticalOrder a₀) X < 0) :
    ∀ᶠ a in 𝓝 a₀, ∀ X ∈ J, fractionalRace a (criticalOrder a) X < 0 := by
  apply hJ.eventually_forall_of_forall_eventually
  intro X hX
  have hc : ContinuousAt criticalOrder a₀ :=
    ((continuousOn_criticalOrder hRH) a₀ ha₀).continuousAt (Ioi_mem_nhds ha₀)
  have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (a₀,X)) (𝓝 a₀) := continuous_fst.tendsto _
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (a₀,X)) (𝓝 X) := continuous_snd.tendsto _
  have hr := (criticalOrder_spec_of_strictAnti hRH ha₀ (peak_strictAnti_order hRH ha₀)).1
  exact (tendsto_fractionalRace_params ha₀ hr (hJpos hX) hfst (hc.tendsto.comp hfst) hsnd).eventually_lt_const (hneg X hX)

/-- A neighbourhood of the crossing works uniformly on every fixed compact
subset of the certified scale interval `0 < X ≤ 10^6`. -/
theorem criticalRace_neg_near_alphaStar_finite (hRH : RH4) {J : Set ℝ}
    (hJ : IsCompact J) (hdom : J ⊆ Ioc 0 (10^6 : ℝ)) :
    ∀ᶠ a in 𝓝 alphaStar, ∀ X ∈ J, fractionalRace a (criticalOrder a) X < 0 := by
  obtain ⟨ha,hr⟩ := alphaStar_spec hRH
  apply criticalRace_neg_near_on_compact hRH (alphaStar_pos hRH) hJ (fun _ hX ↦ (hdom hX).1)
  intro X hX
  rw [hr, fractionalRace_one_eq_expRace (alphaStar_pos hRH) (hdom hX).1]
  exact expRace_finite_scales ha.1.le ha.2.le (hdom hX).1 (by norm_num at *; exact (hdom hX).2)

/-- The compact-family estimate gives a single scale beyond which all races in a
closed interval around any positive sharpness are strictly negative. -/
theorem criticalRace_neg_near_atTop (hRH : RH4) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ X₁ : ℝ, ∀ᶠ a in 𝓝 a₀, ∀ X ≥ X₁, fractionalRace a (criticalOrder a) X < 0 := by
  obtain ⟨c,hc,hbound⟩ := fractionalRace_criticalOrder_uniform_compact (I := Icc (a₀/2) (a₀+1))
    hRH isCompact_Icc (fun _ ha ↦ (half_pos ha₀).trans_le ha.1)
  have hn : ∀ᶠ X : ℝ in atTop, ∀ a ∈ Icc (a₀/2) (a₀+1), fractionalRace a (criticalOrder a) X < 0 := by
    filter_upwards [hbound,eventually_gt_atTop (1:ℝ)] with X hX hX1 a ha
    exact (hX a ha).trans_lt (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc)
      (Real.sqrt_pos.mpr (zero_lt_one.trans hX1))) (pow_pos (Real.log_pos hX1) 2))
  obtain ⟨X₁,hland⟩ := eventually_atTop.mp hn
  refine ⟨X₁,?_⟩
  filter_upwards [Icc_mem_nhds (show a₀/2 < a₀ by linarith) (show a₀ < a₀+1 by linarith)] with a ha X hX
  exact hland X hX a ha

/-- The small-scale estimate and the sign at a fixed sharpness suffice for local
coincidence. The compact middle range and the large-scale range are discharged here. -/
theorem allScaleOrder_eq_criticalOrder_near_of_small_scales (hRH : RH4) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hneg : ∀ X > 0, fractionalRace a₀ (criticalOrder a₀) X < 0)
    (hsmall : ∃ b > 0, ∀ᶠ a in 𝓝 a₀, ∀ X ∈ Ioc 0 b, fractionalRace a (criticalOrder a) X < 0) :
    ∃ l u : ℝ, 0 < l ∧ l < a₀ ∧ a₀ < u ∧ ∀ a ∈ Ioo l u, allScaleOrder a = criticalOrder a := by
  obtain ⟨b,hb,hs⟩ := hsmall
  obtain ⟨B,hB⟩ := criticalRace_neg_near_atTop hRH ha₀
  have hm := criticalRace_neg_near_on_compact (J := Icc b B) hRH ha₀ isCompact_Icc
    (fun _ hX ↦ hb.trans_le hX.1) (fun X hX ↦ hneg X (hb.trans_le hX.1))
  have he : ∀ᶠ a in 𝓝 a₀, allScaleOrder a = criticalOrder a := by
    filter_upwards [hs,hm,hB,Ioi_mem_nhds ha₀] with a h₁ h₂ h₃ ha
    have hmem : criticalOrder a ∈ admissibleOrders a := by
      refine ⟨(criticalOrder_spec_of_strictAnti hRH ha (peak_strictAnti_order hRH ha)).1,?_⟩
      intro X hX
      rcases le_or_gt X b with h | h
      · exact (h₁ X ⟨hX,h⟩).le
      rcases le_or_gt X B with h' | h'
      · exact (h₂ X ⟨h.le,h'⟩).le
      · exact (h₃ X h'.le).le
    exact (allScaleOrder_eq_criticalOrder_iff hRH ha ⟨_,hmem⟩).2 hmem
  obtain ⟨l,u,⟨hl,hu⟩,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  refine ⟨max l (a₀/2),u,(half_pos ha₀).trans_le (le_max_right ..),
    max_lt hl (by linarith),hu,?_⟩
  intro a ha
  exact hi ⟨(le_max_left ..).trans_lt ha.1,ha.2⟩

end Fujii
