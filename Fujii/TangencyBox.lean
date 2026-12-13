import Fujii.TangencyMellin
import Fujii.RaceContinuity

/-! # The local tangency box in §4

Five explicit comparisons of full Mellin integrals suffice to isolate the stationary
zero of the prime race. `LineComparisons` gives the precise interface to the independent
interval computation. The maximum is taken on the paper's closed scale interval.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace Fujii.Tangency

def orderLo : ℝ := 21977173175 / 10^11
def orderHi : ℝ := 21977173177 / 10^11
def scaleCenter : ℝ := 39734443 / 10^7
def logRadius : ℝ := 1 / 10^4
def logCenter := Real.log scaleCenter
def orders := Icc orderLo orderHi
def heights := Icc (logCenter - logRadius) (logCenter + logRadius)

/-- Comparisons with outward error bounds on the entire infinite integrals, including the
prime tail. The ordinate `y` equals `log X`. All numbers defining the box are rational. -/
structure LineComparisons : Prop where
  order : ∀ r ∈ orders, ∀ y ∈ heights,
    (line 3 r y (fun t ↦ logGamma (vertical 3 t))).re < -4
  curvature : ∀ r ∈ orders, ∀ y ∈ heights,
    (line 3 r y (fun t ↦ vertical 3 t ^ 2)).re < -10
  centerSlope : ∀ r ∈ orders, |(line 3 r logCenter (vertical 3)).re| < 1 / 10^7
  leftValue : 3 / 10^11 < (line 3 orderLo logCenter (fun _ ↦ 1)).re
  rightValue : (line 3 orderHi logCenter (fun _ ↦ 1)).re < -(7 / 10^11)

private abbrev F (r y : ℝ) := fractionalRace 1 r (Real.exp y)
private def peak (r : ℝ) := sSup (F r '' heights)
private lemma lo_lt_hi : orderLo < orderHi := by norm_num [orderLo, orderHi]
private lemma pos_of_mem {r : ℝ} (hr : r ∈ orders) : 0 < r :=
  lt_of_lt_of_le (by norm_num [orderLo]) hr.1
private lemma radius_pos : 0 < logRadius := by norm_num [logRadius]
private lemma center_mem : logCenter ∈ heights := ⟨by linarith [radius_pos], by linarith [radius_pos]⟩

private lemma scale_diff {r : ℝ} (hr : r ∈ orders) : Differentiable ℝ (F r) :=
  fun y ↦ (hasDerivAt_logScale (d := 3) (by norm_num) (pos_of_mem hr) y).differentiableAt

private lemma slope_drop (h : LineComparisons) {r : ℝ} (hr : r ∈ orders)
    {u v : ℝ} (hu : u ∈ heights) (hv : v ∈ heights) (huv : u < v) :
    deriv (F r) v - deriv (F r) u < -10 * (v-u) := by
  have hd : Differentiable ℝ (deriv (F r)) := fun y ↦
    (hasDerivAt_logScale_deriv (d := 3) (by norm_num) (pos_of_mem hr) y).differentiableAt
  apply (convex_Icc (𝕜 := ℝ) _ _).image_sub_lt_mul_sub_of_deriv_lt hd.continuous.continuousOn hd.differentiableOn
    _ u hu v hv huv
  intro y hy
  rw [(hasDerivAt_logScale_deriv (d := 3) (by norm_num) (pos_of_mem hr) y).deriv]
  exact h.curvature r hr y (interior_subset hy)

private lemma slope_anti (h : LineComparisons) {r : ℝ} (hr : r ∈ orders) :
    StrictAntiOn (deriv (F r)) heights := by
  intro u hu v hv huv
  linarith only [slope_drop h hr hu hv huv, huv]

private lemma center_slope (h : LineComparisons) {r : ℝ} (hr : r ∈ orders) :
    |deriv (F r) logCenter| < 1 / 10^7 := by
  rw [(hasDerivAt_logScale (d := 3) (by norm_num) (pos_of_mem hr) _).deriv]
  exact h.centerSlope _ hr

private lemma exists_stationary (h : LineComparisons) {r : ℝ} (hr : r ∈ orders) :
    ∃ y ∈ heights, deriv (F r) y = 0 := by
  let l := logCenter - logRadius
  let u := logCenter + logRadius
  have hl : l < logCenter := by dsimp [l]; linarith [radius_pos]
  have hu : logCenter < u := by dsimp [u]; linarith [radius_pos]
  have hL := slope_drop h hr (left_mem_Icc.mpr (hl.trans hu).le) center_mem hl
  have hU := slope_drop h hr center_mem (right_mem_Icc.mpr (hl.trans hu).le) hu
  obtain ⟨hneg, hpos⟩ := abs_lt.mp (center_slope h hr)
  have hsign : 0 ∈ Icc (deriv (F r) u) (deriv (F r) l) := by
    dsimp only [l,u] at *
    unfold logRadius at hL hU ⊢
    constructor <;> linarith only [hL,hU,hneg,hpos]
  have hc : ContinuousOn (deriv (F r)) (Icc l u) := fun y _ ↦
    (hasDerivAt_logScale_deriv (d := 3) (by norm_num) (pos_of_mem hr) y).continuousAt.continuousWithinAt
  exact intermediate_value_Icc' (hl.trans hu).le hc hsign

/-- A decreasing slope bounds a differentiable graph by each of its tangent lines. -/
private lemma le_tangent {r u v : ℝ} (hr : r ∈ orders) (ha : AntitoneOn (deriv (F r)) heights)
    (hu : u ∈ heights) (hv : v ∈ heights) : F r v ≤ F r u + deriv (F r) u * (v-u) := by
  have hd := scale_diff hr
  rcases lt_trichotomy u v with h | rfl | h
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope (F r) h hd.continuous.continuousOn hd.differentiableOn
    have hcu : c ∈ heights := ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
    have hm := mul_le_mul_of_nonneg_right (ha hu hcu hc.1.le) (sub_nonneg.mpr h.le)
    rw [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he] at hm
    linarith only [hm]
  · simp
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope (F r) h hd.continuous.continuousOn hd.differentiableOn
    have hcu : c ∈ heights := ⟨hv.1.trans hc.1.le, hc.2.le.trans hu.2⟩
    have hm := mul_le_mul_of_nonneg_right (ha hcu hu hc.2.le) (sub_nonneg.mpr h.le)
    rw [(eq_div_iff (sub_ne_zero.mpr h.ne')).mp he] at hm
    linarith only [hm]

private lemma right_negative (h : LineComparisons) {v : ℝ} (hv : v ∈ heights) : F orderHi v < 0 := by
  have hr : orderHi ∈ orders := right_mem_Icc.mpr lo_lt_hi.le
  have ht := le_tangent hr (slope_anti h hr).antitoneOn center_mem hv
  have hv' : |v-logCenter| ≤ logRadius := abs_le.mpr ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
  have hm := mul_le_mul (center_slope h hr).le hv' (abs_nonneg _) (show (0:ℝ) ≤ 1/10^7 by norm_num)
  rw [← abs_mul] at hm
  have hn := h.rightValue
  rw [line_one_eq_race (by norm_num : (1:ℝ)<3) (pos_of_mem hr)] at hn
  change F orderHi logCenter < _ at hn
  unfold logRadius at hm
  linarith only [ht, (le_abs_self _).trans hm, hn]

private lemma value_le_peak {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights) : F r y ≤ peak r :=
  le_csSup (isCompact_Icc.bddAbove_image (scale_diff hr).continuous.continuousOn) ⟨y,hy,rfl⟩

private lemma eq_peak (h : LineComparisons) {r y : ℝ} (hr : r ∈ orders) (hy : y ∈ heights)
    (he : deriv (F r) y = 0) : F r y = peak r := by
  apply le_antisymm (value_le_peak hr hy)
  apply csSup_le (s := F r '' heights) ⟨_,⟨y,hy,rfl⟩⟩
  rintro _ ⟨v,hv,rfl⟩
  simpa [he] using le_tangent hr (slope_anti h hr).antitoneOn hy hv

private lemma order_anti (h : LineComparisons) {y : ℝ} (hy : y ∈ heights) :
    StrictAntiOn (fun r ↦ F r y) orders := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun r hr ↦ (hasDerivAt_order (d := 3) (by norm_num) (pos_of_mem hr) y).continuousAt.continuousWithinAt
  · intro r hr
    have hr' := interior_subset hr
    rw [(hasDerivAt_order (d := 3) (by norm_num) (pos_of_mem hr') y).deriv]
    linarith only [h.order r hr' y hy]

private lemma peak_anti (h : LineComparisons) : StrictAntiOn peak orders := by
  intro r hr q hq hrq
  obtain ⟨y,hy,he⟩ := exists_stationary h hq
  rw [←eq_peak h hq hy he]
  exact (order_anti h hy hr hq hrq).trans_le (value_le_peak hr hy)

private lemma peak_cont : ContinuousOn peak orders := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply isCompact_Icc.continuous_sSup (f := fun (r : orders) y ↦ F r y)
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_fractionalRace_params one_pos (pos_of_mem p.1.property) (Real.exp_pos p.2) tendsto_const_nhds
    (continuous_subtype_val.comp continuous_fst |>.tendsto _) (Real.continuous_exp.comp continuous_snd |>.tendsto _)

private lemma existsUnique_log_pair (h : LineComparisons) :
    ∃! p : ℝ × ℝ, p.1 ∈ orders ∧ p.2 ∈ heights ∧ F p.1 p.2 = 0 ∧ deriv (F p.1) p.2 = 0 := by
  have hlo : orderLo ∈ orders := left_mem_Icc.mpr lo_lt_hi.le
  have hhi : orderHi ∈ orders := right_mem_Icc.mpr lo_lt_hi.le
  have hlval := h.leftValue
  rw [line_one_eq_race (by norm_num : (1:ℝ)<3) (pos_of_mem hlo)] at hlval
  change _ < F orderLo logCenter at hlval
  have left : 0 < peak orderLo := lt_of_lt_of_le (by linarith only [hlval]) (value_le_peak hlo center_mem)
  obtain ⟨z,hz,hez⟩ := exists_stationary h hhi
  have right : peak orderHi < 0 := (eq_peak h hhi hz hez) ▸ right_negative h hz
  obtain ⟨r,hr,her⟩ := intermediate_value_Icc' lo_lt_hi.le peak_cont (show 0 ∈ Icc _ _ from ⟨right.le,left.le⟩)
  obtain ⟨y,hy,hey⟩ := exists_stationary h hr
  refine ⟨(r,y), ⟨hr,hy,(eq_peak h hr hy hey).trans her,hey⟩, ?_⟩
  rintro ⟨q,v⟩ ⟨hq,hv,h0,h1⟩
  have heq : q = r := (peak_anti h).injOn hq hr (((eq_peak h hq hv h1).symm.trans h0).trans her.symm)
  subst q
  exact Prod.ext rfl ((slope_anti h hr).injOn hv hy (h1.trans hey.symm))

/-- The paper's pair of equations in its positive scale coordinate. -/
def StationaryZero (p : ℝ × ℝ) : Prop :=
  p.1 ∈ orders ∧ 0 < p.2 ∧ |Real.log (p.2 / scaleCenter)| ≤ logRadius ∧
    fractionalRace 1 p.1 p.2 = 0 ∧ deriv (fractionalRace 1 p.1) p.2 = 0

private lemma center_pos : 0 < scaleCenter := by norm_num [scaleCenter]

private lemma heights_iff {X : ℝ} (hX : 0 < X) :
    Real.log X ∈ heights ↔ |Real.log (X / scaleCenter)| ≤ logRadius := by
  rw [Real.log_div hX.ne' center_pos.ne', abs_le]
  change (_ ≤ _ ∧ _ ≤ _) ↔ _
  unfold logCenter
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

private lemma scale_slope {r X : ℝ} (hr : r ∈ orders) (hX : 0 < X) :
    deriv (fractionalRace 1 r) X = deriv (F r) (Real.log X) / X := by
  rw [(hasDerivAt_scale (d := 3) (by norm_num) (pos_of_mem hr) hX).deriv,
    (hasDerivAt_logScale (d := 3) (by norm_num) (pos_of_mem hr) _).deriv]

private lemma stationary_log_iff {r X : ℝ} (hX : 0 < X) :
    StationaryZero (r,X) ↔ r ∈ orders ∧ Real.log X ∈ heights ∧
      F r (Real.log X) = 0 ∧ deriv (F r) (Real.log X) = 0 := by
  simp only [StationaryZero, hX, true_and, heights_iff hX, F, Real.exp_log hX]
  constructor <;> rintro ⟨hr,hy,he,hd⟩ <;> refine ⟨hr,hy,he,?_⟩
  · rw [scale_slope hr hX] at hd
    exact (div_eq_zero_iff.mp hd).resolve_right hX.ne'
  · rw [scale_slope hr hX, hd, zero_div]

/-- The five line comparisons isolate exactly one stationary zero on the paper's closed box.
No zero data for a Dirichlet L-function or RH hypothesis enters this implication. -/
theorem existsUnique_stationaryZero (h : LineComparisons) : ∃! p, StationaryZero p := by
  obtain ⟨⟨r,y⟩,hs,hu⟩ := existsUnique_log_pair h
  refine ⟨(r,Real.exp y), (stationary_log_iff (Real.exp_pos y)).2 (by simpa using hs), ?_⟩
  rintro ⟨q,X⟩ hq
  have hX : 0 < X := hq.2.1
  have he := hu (q,Real.log X) ((stationary_log_iff hX).1 hq)
  apply Prod.ext
  · exact show q = r from congrArg Prod.fst he
  · simpa [Real.exp_log hX] using congrArg (fun p ↦ Real.exp p.2) he

/-- Derivative signs in the original variables, including the `1/X²` factor at a critical point. -/
theorem derivatives_at_stationaryZero (h : LineComparisons) {p : ℝ × ℝ} (hs : StationaryZero p) :
    deriv (fun q ↦ fractionalRace 1 q p.2) p.1 < -4 ∧
      deriv (deriv (fractionalRace 1 p.1)) p.2 < -10 / p.2^2 := by
  rcases p with ⟨r,X⟩
  have hfirst := ((stationary_log_iff hs.2.1).1 hs).2.2.2
  obtain ⟨hr,hX,hy,_,_⟩ := hs
  have hlog := (heights_iff hX).2 hy
  rw [(hasDerivAt_logScale (d := 3) (by norm_num) (pos_of_mem hr) _).deriv] at hfirst
  constructor
  · have hd := hasDerivAt_order (d := 3) (by norm_num) (pos_of_mem hr) (Real.log X)
    rw [Real.exp_log hX] at hd
    rw [hd.deriv]; exact h.order _ hr _ hlog
  · rw [(hasDerivAt_scale_deriv (d := 3) (by norm_num) (pos_of_mem hr) hX).deriv, hfirst, sub_zero]
    exact div_lt_div_of_pos_right (h.curvature _ hr _ hlog) (sq_pos_of_pos hX)

/-- Within the order box, lowering the order already gives a positive lead at the same scale. -/
theorem positive_below_stationaryZero (h : LineComparisons) {p : ℝ × ℝ} (hs : StationaryZero p)
    {r : ℝ} (hr : r ∈ orders) (hlt : r < p.1) : 0 < fractionalRace 1 r p.2 := by
  rcases p with ⟨q,X⟩
  obtain ⟨hq,hX,hy,h0,_⟩ := hs
  have hlt' := order_anti h ((heights_iff hX).2 hy) hr hq hlt
  simpa [F, Real.exp_log hX, h0] using hlt'

/-- Any stationary zero is strictly inside the order interval and within `10⁻⁸` in log scale. -/
theorem stationaryZero_interior (h : LineComparisons) {p : ℝ × ℝ} (hs : StationaryZero p) :
    p.1 ∈ Ioo orderLo orderHi ∧ |Real.log (p.2 / scaleCenter)| < 1/10^8 := by
  have hzero := ((stationary_log_iff hs.2.1).1 hs).2.2.2
  obtain ⟨hr,hX,hy,h0,_⟩ := hs
  have hy' := (heights_iff hX).2 hy
  have hpeak : peak p.1 = 0 := (eq_peak h hr hy' hzero).symm.trans (by simpa [F,Real.exp_log hX] using h0)
  constructor
  · refine ⟨hr.1.lt_of_ne ?_, hr.2.lt_of_ne ?_⟩
    · intro he
      have hl := h.leftValue
      rw [he,line_one_eq_race (by norm_num : (1:ℝ)<3) (pos_of_mem hr)] at hl
      change _ < F p.1 logCenter at hl
      linarith only [hl, value_le_peak hr center_mem, hpeak]
    · intro he
      have hn := right_negative h hy'
      rw [←he] at hn
      simp [F, Real.exp_log hX,h0] at hn
  · rw [Real.log_div hX.ne' center_pos.ne', ← show logCenter = Real.log scaleCenter from rfl]
    obtain ⟨hneg,hpos⟩ := abs_lt.mp (center_slope h hr)
    rcases lt_trichotomy (Real.log p.2) logCenter with hlt | heq | hgt
    · have hd := slope_drop h hr hy' center_mem hlt
      rw [hzero] at hd
      rw [abs_of_neg (sub_neg.mpr hlt)]
      linarith only [hd,hneg]
    · rw [heq,sub_self,abs_zero]; norm_num
    · have hd := slope_drop h hr center_mem hy' hgt
      rw [hzero] at hd
      rw [abs_of_pos (sub_pos.mpr hgt)]
      linarith only [hd,hpos]

end Fujii.Tangency
