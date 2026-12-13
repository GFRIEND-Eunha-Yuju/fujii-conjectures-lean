import Fujii.TangencyMeshPrimeSeeds
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp

/-! Kernel-checked, outward-rounded bounds for the seed logarithms. -/
namespace Fujii.Tangency.MeshPrimes
open Inclusion Inclusion.IntervalDyadicReal

private def endpoint (q : ℤ) : _root_.Dyadic := (q : _root_.Dyadic) >>> (160 : ℕ)

private theorem endpoint_real (q : ℤ) : Dyadic.toReal (endpoint q) = (q : ℝ) / scale := by
  simp [endpoint, Dyadic.toReal, Dyadic.toRat_shiftRight_nat, scale]
  norm_num

def expUpper (x : _root_.Dyadic) (r : ℚ) : Bool :=
  match (expPoint x 160).ub with
  | ⊤ => false
  | (d : _root_.Dyadic) => decide (d.toRat ≤ r)

def expLower (x : _root_.Dyadic) (r : ℚ) : Bool :=
  match (expPoint x 160).lb with
  | ⊥ => false
  | (d : _root_.Dyadic) => decide (r ≤ d.toRat)

private theorem expUpper_sound {x : _root_.Dyadic} {r : ℚ} (h : expUpper x r = true) :
    Real.exp (Dyadic.toReal x) ≤ (r : ℝ) := by
  have hm := expPoint_mem x 160
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hm
  unfold expUpper at h
  cases hc : (expPoint x 160).ub with
  | top => simp [hc] at h
  | coe d =>
    rw [hc] at h
    exact (hm.2 d hc).trans (Rat.cast_le.mpr (of_decide_eq_true h))

private theorem expLower_sound {x : _root_.Dyadic} {r : ℚ} (h : expLower x r = true) :
    (r : ℝ) ≤ Real.exp (Dyadic.toReal x) := by
  have hm := expPoint_mem x 160
  rw [mem_iff_mem_map, Interval.mem_map_iff] at hm
  unfold expLower at h
  cases hc : (expPoint x 160).lb with
  | bot => simp [hc] at h
  | coe d =>
    rw [hc] at h
    exact (Rat.cast_le.mpr (of_decide_eq_true h)).trans (hm.1 d hc)

/-- Two integer-dyadic exponential checks for a given proposed log center. -/
def logCheck (p : ℕ) (q : ℤ) : Bool :=
  expUpper (endpoint (q - 2^30)) (39734443 / (10^7 * p)) &&
    expLower (endpoint (q + 2^30)) (39734443 / (10^7 * p))

theorem logCheck_sound {p : ℕ} {q : ℤ} (hp : 0 < p) (h : logCheck p q = true) : LogOK p q := by
  have ⟨hl, hu⟩ := Bool.and_eq_true_iff.mp h
  have hl' := expUpper_sound hl
  have hu' := expLower_sound hu
  simp only [endpoint_real, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast,
    Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at hl' hu'
  have hε : (2:ℝ)^30 / scale = 1/2^130 := by norm_num [scale]
  rw [sub_div, hε] at hl'
  rw [add_div, hε] at hu'
  apply logOK_of_exp hp
  · simpa only [scaleCenter, div_div] using hl'
  · simpa only [scaleCenter, div_div] using hu'

end Fujii.Tangency.MeshPrimes
