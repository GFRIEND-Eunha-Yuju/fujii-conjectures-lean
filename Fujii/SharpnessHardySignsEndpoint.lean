import Fujii.SharpnessHardySignsDisks
import Fujii.SharpnessHardySignsSum

/-! Transfer checks at the original integer catalog endpoints to a strict Hardy sign. -/
open Fujii.SharpnessFine.PairBounds Fujii.SharpnessBetaEuler
open Fujii.SharpnessZeroCatalog (betaHardy)
namespace Fujii.SharpnessHardySigns
set_option maxHeartbeats 3000000

/-- The two endpoint checks use the same Euler table, the original denominator and the stored centers. -/
def pairCheck (c : Params) (ns : List Node) (i : Fin 1000) : Bool :=
  let p := (rowAt i.val).lo
  let d := bracketDen (focusAt i)
  let v := valueRow i
  endpointCheck c ns p d (v.loRe,v.loIm) && endpointCheck c ns (p+5) d (v.hiRe,v.hiIm)

set_option maxRecDepth 32768 in
private theorem focused_heights_checked : (List.range 162).all (fun j ↦ decide
    ((rowAt j).lo + 5 ≤ 250 * bracketDen true)) = true := by decide +kernel

/-- The entire high-precision group lies below the height cut for its Euler truncation. -/
theorem focused_height {i : Fin 1000} (hi : i.val < 162) : catalogHi i ≤ 250 := by
  have h := of_decide_eq_true (List.all_eq_true.mp focused_heights_checked _ (List.mem_range.mpr hi))
  have hd := (bracketDen_pos (focusAt i))
  apply (div_le_iff₀ hd).mpr
  simp only [focusAt, decide_eq_true hi]
  exact_mod_cast h

set_option exponentiation.threshold 16384 in
private theorem low_budget : (256*((bracketDen false:ℤ):ℝ)) *
    (radius 269 + ((low.m+low.j:ℕ):ℝ) * eps low.termBits) ≤ 1/2 := by
  norm_num [radius, eps, low, bracketDen]

set_option exponentiation.threshold 16384 in
private theorem high_budget : (256*((bracketDen true:ℤ):ℝ)) *
    (radius 3712 + ((high.m+high.j:ℕ):ℝ) * eps high.termBits) ≤ 1/2 := by
  norm_num [radius, eps, high, bracketDen]

private theorem point_one (x y : ℤ) : point (x,y) 1 = ⟨x, y⟩ := by simp [point]

private theorem sign_of_pairCheck (c : Params) (H : Good c) (ns : List Node)
    (hn : ns.length = c.m+c.j) (hv : allFrom (nodeCheck c) 0 ns = true) (i : Fin 1000)
    {R : ℝ} (hbudget : diskScale i * (R + ((c.m+c.j:ℕ):ℝ)*eps c.termBits) ≤ 1/2)
    (hR : ∀ t ∈ Set.Icc (catalogLo i) (catalogHi i),
      ‖lineValue t - flatApprox (vertical (1/2) t) c.m c.j‖ ≤ R)
    (hcheck : pairCheck c ns i = true) : betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0 := by
  obtain ⟨hl, hm, hh⟩ := catalog_endpoint_bounds i
  have hd : 0 < bracketDen (focusAt i) := by exact_mod_cast bracketDen_pos (focusAt i)
  have htl : |catalogLo i| ≤ 1127 := by rw [abs_of_nonneg (by linarith only [hl])]; exact hm.le.trans hh
  have hth : |catalogHi i| ≤ 1127 := by rw [abs_of_nonneg (by linarith only [hl,hm])]; exact hh
  unfold pairCheck at hcheck
  obtain ⟨hc₁,hc₂⟩ := Bool.and_eq_true_iff.mp hcheck
  apply hardy_sign_of_disks i
  · have h := disk_of_endpointCheck c H ns hn hv (p := (rowAt i.val).lo) (d := bracketDen (focusAt i)) hd htl (hR _ ⟨le_rfl,hm.le⟩) hbudget hc₁
    simpa only [point_one, diskScale, lineValue, catalogLo, ValueRow.lo] using h
  · have h := disk_of_endpointCheck c H ns hn hv (p := (rowAt i.val).lo + 5) (d := bracketDen (focusAt i)) hd hth (hR _ ⟨hm.le,le_rfl⟩) hbudget hc₂
    simpa only [point_one, diskScale, lineValue, catalogHi, ValueRow.hi] using h

/-- Low-precision integer checks at one catalog row imply the original strict sign. -/
theorem low_sign_of_check (ns : List Node) (hn : ns.length = 1674)
    (hv : allFrom (nodeCheck low) 0 ns = true) (i : Fin 1000) (hi : 162 ≤ i.val)
    (hc : pairCheck low ns i = true) : betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0 := by
  refine sign_of_pairCheck low low_good ns hn hv i (R := radius 269) ?_ ?_ hc
  · simpa only [diskScale, focusAt, decide_eq_false (Nat.not_lt.mpr hi)] using low_budget
  · intro t ht
    obtain ⟨hl,-,hh⟩ := catalog_endpoint_bounds i
    exact norm_sub_flatApprox_low_bracket (by rw [vertical_re]) (by rw [vertical_re]; norm_num)
      (by rw [vertical_im, abs_of_nonneg (by linarith only [ht.1,hl])]; exact ht.2.trans hh)

/-- High-precision integer checks at one catalog row imply the original strict sign. -/
theorem high_sign_of_check (ns : List Node) (hn : ns.length = 6074)
    (hv : allFrom (nodeCheck high) 0 ns = true) (i : Fin 1000) (hi : i.val < 162)
    (hc : pairCheck high ns i = true) : betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0 := by
  refine sign_of_pairCheck high high_good ns hn hv i (R := radius 3712) ?_ ?_ hc
  · simpa only [diskScale, focusAt, decide_eq_true hi] using high_budget
  · intro t ht
    have hl := (catalog_endpoint_bounds i).1
    exact norm_sub_flatApprox_high_bracket (by rw [vertical_re]) (by rw [vertical_re]; norm_num)
      (by rw [vertical_im, abs_of_nonneg (by linarith only [ht.1,hl])]; exact ht.2.trans (focused_height hi))

end Fujii.SharpnessHardySigns
