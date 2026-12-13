import Fujii.OpenQuestions
import Fujii.TangencyBox
import TenProgress.PhaseConsequences

/-! # The local tangency and the all-scale order in Section 4 -/
noncomputable section
open Set
namespace Fujii.Tangency

/-- The stationary-zero box uses the paper's scale coordinate and rational endpoints. -/
theorem stationaryZero_iff_paper (p : ℝ × ℝ) : StationaryZero p ↔ OpenQuestions.tangencyInBox p := by
  have hlo : orderLo = 0.21977173175 := by norm_num [orderLo]
  have hhi : orderHi = 0.21977173177 := by norm_num [orderHi]
  have hc : scaleCenter = 3.9734443 := by norm_num [scaleCenter]
  have hv : logRadius = (10 : ℝ)⁻¹ ^ 4 := by norm_num [logRadius]
  simp only [StationaryZero, OpenQuestions.tangencyInBox, orders, Set.mem_Icc, hlo, hhi, hc, hv,
    and_assoc]

/-- The five line comparisons imply the literal existence and uniqueness assertion in the paper. -/
theorem uniqueBoxTangency_of_comparisons (h : LineComparisons) : OpenQuestions.uniqueBoxTangency := by
  obtain ⟨p, hp, hu⟩ := existsUnique_stationaryZero h
  exact ⟨p, (stationaryZero_iff_paper p).mp hp, fun q hq ↦ hu q ((stationaryZero_iff_paper q).mpr hq)⟩

/-- The local maximum supplies the lower bound on `g(1)` preceding the second conjecture. -/
theorem order_le_allScaleOrder (hRH : RH4) (h : LineComparisons) {p : ℝ × ℝ}
    (hp : StationaryZero p) : p.1 ≤ allScaleOrder 1 := by
  by_contra! hlt
  have hi := (stationaryZero_interior h hp).1
  obtain ⟨r, hlow, hrp⟩ := exists_between (max_lt hi.1 hlt)
  have hr : r ∈ orders := ⟨((le_max_left _ _).trans_lt hlow).le, (hrp.trans hi.2).le⟩
  have hadm : r ∈ admissibleOrders 1 := by
    rw [(TenProgress.admissible_ray hRH one_pos).1]
    exact ((le_max_right _ _).trans_lt hlow).le
  exact (hadm.2 p.2 hp.2.1).not_gt (positive_below_stationaryZero h hp hr hrp)

/-- At the isolated pair, global nonpositivity is precisely the additional assertion of Conjecture 2. -/
theorem finiteScaleThreshold_iff_all_scales (hRH : RH4) (h : LineComparisons)
    {p : ℝ × ℝ} (hp : StationaryZero p) : OpenQuestions.finiteScaleThreshold ↔
    ∀ X > 0, fractionalRace 1 p.1 X ≤ 0 := by
  constructor
  · rintro ⟨q,hq,he⟩
    obtain rfl : q = p := (existsUnique_stationaryZero h).unique ((stationaryZero_iff_paper q).mpr hq) hp
    rw [← he]
    have hadm : allScaleOrder 1 ∈ admissibleOrders 1 := by
      exact (congrArg (fun s : Set ℝ ↦ allScaleOrder 1 ∈ s)
        (TenProgress.admissible_ray hRH (a := 1) one_pos).1).mpr
          (Set.mem_Ici.mpr (le_refl (allScaleOrder 1)))
    exact hadm.2
  · intro hs
    have hr : 0 < p.1 := lt_of_lt_of_le (by norm_num [orderLo] : 0 < orderLo) hp.1.1
    exact ⟨p, (stationaryZero_iff_paper p).mp hp,
      le_antisymm (allScaleOrder_le_of_admissible ⟨hr,hs⟩) (order_le_allScaleOrder hRH h hp)⟩

end Fujii.Tangency
