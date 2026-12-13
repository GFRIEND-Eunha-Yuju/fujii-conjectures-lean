import Fujii.CriticalCurve
import Fujii.RaceContinuity
import Fujii.FifthOrderWitness

/-! The all-scale order `g(a)` from §3 of *On the Fujii conjectures*. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Fujii

/-- Positive orders for which the prime race is nonpositive at every positive scale. -/
def admissibleOrders (a : ℝ) : Set ℝ := {r | 0 < r ∧ ∀ X > 0, fractionalRace a r X ≤ 0}

/-- The real infimum in the definition on p. 10. Statements about the endpoint use
nonemptiness of the set over which the infimum is taken. -/
def allScaleOrder (a : ℝ) : ℝ := sInf (admissibleOrders a)

theorem criticalOrder_le_of_admissible (hRH : RH4) {a r : ℝ} (ha : 0 < a)
    (hr : r ∈ admissibleOrders a) : criticalOrder a ≤ r := by
  by_contra! h
  obtain ⟨X, hX, hpos⟩ := (((lemma_three_two hRH).2.2 a ha).2.2.1 r ⟨hr.1,h⟩ 0 0).1
  exact (hr.2 X hX).not_gt hpos

/-- Under `RH4` the positive-order restriction causes no open endpoint at zero. -/
theorem isClosed_admissibleOrders (hRH : RH4) {a : ℝ} (ha : 0 < a) : IsClosed (admissibleOrders a) := by
  rw [← closure_subset_iff_isClosed]
  intro r hr
  have hsub : admissibleOrders a ⊆ Ici (criticalOrder a) := fun _ h ↦ criticalOrder_le_of_admissible hRH ha h
  have hc : criticalOrder a ≤ r := closure_minimal hsub isClosed_Ici hr
  have hrpos := (((lemma_three_two hRH).2.2 a ha).2.1.1).trans_le hc
  refine ⟨hrpos, fun X hX ↦ ?_⟩
  by_contra! hp
  have he := (continuousAt_fractionalRace_order ha hrpos hX).tendsto.eventually_const_lt hp
  obtain ⟨s,hs,hm⟩ := mem_closure_iff_nhds.mp hr _ he
  exact (hm.2 X hX).not_gt hs

theorem bddBelow_admissibleOrders (a : ℝ) : BddBelow (admissibleOrders a) :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

theorem allScaleOrder_le_of_admissible {a r : ℝ} (hr : r ∈ admissibleOrders a) : allScaleOrder a ≤ r :=
  csInf_le (bddBelow_admissibleOrders a) hr

/-- The real threshold is attained as soon as one admissible order exists. -/
theorem allScaleOrder_mem (hRH : RH4) {a : ℝ} (ha : 0 < a) (hn : (admissibleOrders a).Nonempty) :
    allScaleOrder a ∈ admissibleOrders a :=
  (isClosed_admissibleOrders hRH ha).csInf_mem hn (bddBelow_admissibleOrders a)

theorem criticalOrder_le_allScaleOrder (hRH : RH4) {a : ℝ} (ha : 0 < a) (hn : (admissibleOrders a).Nonempty) :
    criticalOrder a ≤ allScaleOrder a := criticalOrder_le_of_admissible hRH ha (allScaleOrder_mem hRH ha hn)

/-- The finite witness stays positive under simultaneous perturbations of all three parameters. -/
theorem eventually_fractionalRace_gt_at_fifth :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (1,(1/5 : ℝ),4), (103/1000 : ℝ) < fractionalRace p.1 p.2.1 p.2.2 := by
  have h := tendsto_fractionalRace_params (a := 1) (r := 1/5) (X := 4) (by norm_num) (by norm_num) (by norm_num)
    (continuous_fst.tendsto (1,(1/5:ℝ),4)) ((continuous_fst.comp continuous_snd).tendsto (1,(1/5:ℝ),4))
    ((continuous_snd.comp continuous_snd).tendsto (1,(1/5:ℝ),4))
  exact h.eventually_const_lt FifthOrder.fractionalRace_one_fifth_four_gt

/-- An admissible endpoint at the critical order identifies the two thresholds. -/
theorem allScaleOrder_eq_criticalOrder_iff (hRH : RH4) {a : ℝ} (ha : 0 < a)
    (hn : (admissibleOrders a).Nonempty) : allScaleOrder a = criticalOrder a ↔ criticalOrder a ∈ admissibleOrders a :=
  ⟨fun h ↦ h ▸ allScaleOrder_mem hRH ha hn, fun h ↦ le_antisymm (allScaleOrder_le_of_admissible h)
    (criticalOrder_le_allScaleOrder hRH ha hn)⟩

end Fujii
