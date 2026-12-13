import Fujii.SharpnessHardySignsData
import Fujii.SharpnessHardySignsPhase

/-! Kernel-checked transfer from endpoint disks to the real Hardy signs. -/
noncomputable section
open Complex
open scoped ComplexConjugate
open Fujii.SharpnessZeroCatalog (betaHardy)
open Fujii.SharpnessFine.PairBounds
namespace Fujii.SharpnessHardySigns

def ValueRow.lo (r : ValueRow) : ℂ := ⟨r.loRe, r.loIm⟩
def ValueRow.hi (r : ValueRow) : ℂ := ⟨r.hiRe, r.hiIm⟩

def diskScale (i : Fin 1000) : ℝ := 256 * (bracketDen (focusAt i) : ℝ)

theorem diskScale_pos (i : Fin 1000) : 0 < diskScale i :=
  mul_pos (by norm_num) (bracketDen_pos (focusAt i))

private theorem dot_le_error {x y a b : ℂ} (hx : ‖x-a‖ ≤ 2) (hy : ‖y-b‖ ≤ 2) :
    (x * conj y).re ≤ (a * conj b).re + 2*(‖a‖+‖b‖) + 4 := by
  have hxy : x * conj y = a * conj b + ((x-a)*conj b + a * conj (y-b) + (x-a)*conj (y-b)) := by
    rw [map_sub]; ring
  have hab (u v : ℂ) : (u * conj v).re ≤ ‖u‖ * ‖v‖ := by
    simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm (u * conj v)
  have h1 := (hab (x-a) b).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg b))
  have h2 := (hab a (y-b)).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg a))
  have h3 := (hab (x-a) (y-b)).trans (mul_le_mul hx hy (norm_nonneg _) (by norm_num))
  rw [hxy]; simp only [add_re]; linarith only [h1,h2,h3]

/-- Each stored row allows a complex disk of radius two at both scaled endpoints. -/
theorem row_dot_le {x y : ℂ} (r : ValueRow) (hx : ‖x-r.lo‖ ≤ 2) (hy : ‖y-r.hi‖ ≤ 2) :
    (x * conj y).re ≤ (r.dotCeiling : ℝ) := by
  have h := dot_le_error hx hy
  have ha := Complex.norm_le_abs_re_add_abs_im r.lo
  have hb := Complex.norm_le_abs_re_add_abs_im r.hi
  simp only [ValueRow.lo, ValueRow.hi, mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add] at ha hb h
  unfold ValueRow.dotCeiling; push_cast
  simp only [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add]
  linarith only [h, ha, hb]

private theorem unscale {d : ℝ} {x y : ℂ} (hd : 0 < d)
    (h : (((d:ℂ)*x) * conj ((d:ℂ)*y)).re < 0) : (x * conj y).re < 0 := by
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, Complex.re_ofReal_mul] at h
  exact lt_of_not_ge fun hn ↦ h.not_ge (mul_nonneg (mul_pos hd hd).le hn)

private theorem disk_dot_neg {d : ℝ} {x y : ℂ} (r : ValueRow) (hd : 0 < d)
    (hm : r.dotCeiling < 0) (hx : ‖(d:ℂ)*x-r.lo‖ ≤ 2) (hy : ‖(d:ℂ)*y-r.hi‖ ≤ 2) :
    (x * conj y).re < 0 :=
  unscale hd ((row_dot_le r hx hy).trans_lt (by exact_mod_cast hm))

set_option maxHeartbeats 3000000 in
/-- Hardy sign at a catalog row from its two certified complex endpoint values. -/
theorem hardy_sign_of_disks (i : Fin 1000)
    (hlo : ‖(diskScale i : ℂ) * lineValue (catalogLo i) - (valueRow i).lo‖ ≤ 2)
    (hhi : ‖(diskScale i : ℂ) * lineValue (catalogHi i) - (valueRow i).hi‖ ≤ 2) :
    betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0 :=
  (catalog_sign_iff i).mpr (disk_dot_neg (d := diskScale i) (x := lineValue (catalogLo i)) (y := lineValue (catalogHi i)) (valueRow i) (diskScale_pos i)
    (lt_of_le_of_lt (valueRow_margin i) (by decide : (-195025 : ℤ) < 0)) hlo hhi)

end Fujii.SharpnessHardySigns
