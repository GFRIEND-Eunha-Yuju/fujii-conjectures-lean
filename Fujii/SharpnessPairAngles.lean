import Fujii.SharpnessPairNormalization

/-! Phase propagation on each closed dyadic bracket. The large common witness
multiplies the fine ordinate before any reduction to a small angle. -/
noncomputable section
open Complex Set
namespace Fujii.SharpnessFine.PairBounds
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- The source files encode `hi = lo + 5` at the selected denominator. -/
def rowInterval (focus : Bool) (r : PairRow) : Set ℝ :=
  Icc ((r.lo:ℝ)/bracketDen focus) (((r.lo+5:ℤ):ℝ)/bracketDen focus)

theorem bracketDen_pos (b : Bool) : 0 < (bracketDen b : ℝ) := by cases b <;> norm_num [bracketDen]

theorem geometry_bounds {r : PairRow} {b : Bool} (h : geometryCheck b r = true)
    {t : ℝ} (ht : t ∈ rowInterval b r) :
    4 ≤ t ∧ t ≤ 1127 ∧ 4 ≤ atUnit r.q ∧ |t-atUnit r.q| ≤ 10/(unit:ℝ) ∧
    0 ≤ (r.q:ℝ)/wHigh ∧ (r.q:ℝ)/wHigh ≤ 60 := by
  simp only [geometryCheck, decide_eq_true_eq] at h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have hd := bracketDen_pos b
  have hu := unit_pos
  have hw : 0 < (wHigh:ℝ) := by norm_num [wHigh]
  have hq : 4 ≤ atUnit r.q := (le_div_iff₀ hu).mpr (by exact_mod_cast h3)
  have hlo : ((r.q:ℝ)-10)/unit ≤ (r.lo:ℝ)/bracketDen b :=
    (div_le_div_iff₀ hu hd).mpr (by exact_mod_cast h5)
  have hhi : (((r.lo+5:ℤ):ℝ)/bracketDen b) ≤ ((r.q:ℝ)+10)/unit :=
    (div_le_div_iff₀ hd hu).mpr (by exact_mod_cast h6)
  have hpos : 0 ≤ (r.q:ℝ) := (by linarith : (0:ℝ) ≤ 4*unit).trans (by exact_mod_cast h3)
  refine ⟨((le_div_iff₀ hd).mpr (by exact_mod_cast h1)).trans ht.1,
    ht.2.trans ((div_le_iff₀ hd).mpr (by exact_mod_cast h2)), hq, ?_,
    div_nonneg hpos hw.le, (div_le_iff₀ hw).mpr (by exact_mod_cast h4)⟩
  dsimp only [atUnit]; rw [abs_le]; rw [sub_div] at hlo; rw [add_div] at hhi
  constructor <;> linarith only [hlo.trans ht.1, ht.2.trans hhi]

private def approxOffset (q n h : ℤ) : ℝ := (q:ℝ)/wHigh * ((logNum:ℝ)/logDen) -
  (n:ℝ)*(2*((piNumerator:ℝ)/piScale)) - (h:ℝ)/angleDen

private theorem logDen_pos : 0 < (logDen:ℝ) := by norm_num [logDen]
private theorem wHigh_pos : 0 < (wHigh:ℝ) := by norm_num [wHigh]
private theorem angleDen_pos : 0 < (angleDen:ℝ) := by norm_num [angleDen]
private theorem piScale_pos : 0 < (piScale:ℝ) := by norm_num [piScale]

private theorem endpoint_residual {x d q n h : ℤ} (hd : 0 < (d:ℝ))
    (hc : residualCheck x d q n h = true) :
    |(x:ℝ)/d * (witness:ℝ) + approxOffset q n h| ≤ 1/(unit:ℝ) := by
  have checked := of_decide_eq_true hc
  have hv : |(phaseResidual x d q n h : ℝ)| * (unit:ℝ) ≤ (phaseDen d:ℝ) := by exact_mod_cast checked
  have hs : 0 < (phaseDen d:ℝ) := by
    simp only [phaseDen,Int.cast_mul]; exact mul_pos (mul_pos (mul_pos (mul_pos hd wHigh_pos) logDen_pos) piScale_pos) angleDen_pos
  have he : (x:ℝ)/d*(witness:ℝ)+approxOffset q n h = (phaseResidual x d q n h:ℝ)/(phaseDen d:ℝ) := by
    simp only [phaseResidual, phaseDen, approxOffset, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    field_simp [hd.ne',wHigh_pos.ne',logDen_pos.ne',piScale_pos.ne',angleDen_pos.ne']; ring
  rw [he, abs_div, abs_of_pos hs]; exact (div_le_div_iff₀ hs unit_pos).mpr (by simpa using hv)

/-- All points in the closed bracket yield a phase in this disk after the single
certified integer period reduction recorded on its row. -/
theorem reduced_phase_disk {r : PairRow} {t : ℝ} (ht : t ∈ rowInterval true r)
    (hgeom : geometryCheck true r = true) (hc : angleCheck r = true) :
    ‖phase (t*(witness:ℝ) + (r.q:ℝ)/wHigh * Real.log 64) - rect (trigRe r.angle) (trigIm r.angle) fp‖ ≤
      2/(unit:ℝ) + 1/10^21 := by
  simp only [angleCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hn,ha⟩, hlo⟩, hhi⟩ := hc
  have hd := bracketDen_pos true
  have hwI : witness ≤ 0 := by decide +kernel
  have hw : (witness:ℝ) ≤ 0 := by exact_mod_cast hwI
  have l := endpoint_residual hd hlo
  have u := endpoint_residual hd hhi
  have e₀ : |t*(witness:ℝ) + approxOffset r.q r.turns r.angle| ≤ 1/(unit:ℝ) := by
    rw [abs_le] at u l ⊢
    exact ⟨u.1.trans (add_le_add (mul_le_mul_of_nonpos_right ht.2 hw) le_rfl),
      (add_le_add (mul_le_mul_of_nonpos_right ht.1 hw) le_rfl).trans l.2⟩
  have hg := geometry_bounds hgeom ht
  have e₁ : |(r.q:ℝ)/wHigh * (Real.log 64 - (logNum:ℝ)/logDen)| ≤ 60*(6/10^22) := by
    rw [abs_mul,abs_of_nonneg hg.2.2.2.2.1]
    exact mul_le_mul hg.2.2.2.2.2 log64_enclosure (abs_nonneg _) (by norm_num)
  have e₂ : |(2*(r.turns:ℝ))*(Real.pi-(piNumerator:ℝ)/piScale)| ≤ 2*2^2530*(1/2^2620) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hn' : |(r.turns:ℝ)| ≤ 2^2530 := by exact_mod_cast hn
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num)) pi_enclosure (abs_nonneg _) (by positivity)
  let x := t*(witness:ℝ) + (r.q:ℝ)/wHigh * Real.log 64
  let z := (r.angle:ℝ)/angleDen
  let p := (r.turns:ℝ)*(2*Real.pi)
  have he : |x-p-z| ≤ 2/(unit:ℝ) := by
    have eqn : x-p-z = (t*(witness:ℝ) + approxOffset r.q r.turns r.angle) +
        (r.q:ℝ)/wHigh * (Real.log 64 - (logNum:ℝ)/logDen) -
        2*(r.turns:ℝ)*(Real.pi-(piNumerator:ℝ)/piScale) := by dsimp only [x,p,z,approxOffset]; ring
    rw [eqn]; apply (abs_sub _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add e₀ e₁)) e₂).trans
    norm_num [unit]
  have hper : phase x = phase (x-p) := by
    have h := phase_period (x-p) r.turns
    change phase ((x-p)+p) = _ at h
    rwa [sub_add_cancel] at h
  have hz : |z| ≤ 4 := by
    dsimp only [z]; rw [abs_div,abs_of_pos angleDen_pos]; apply (div_le_iff₀ angleDen_pos).mpr
    exact_mod_cast ha
  change ‖phase x - _‖ ≤ _; rw [hper]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (phase z) _).trans (add_le_add ((phase_sub_le _ _).trans he) (trig_columns_disk _ hz))

end Fujii.SharpnessFine.PairBounds
