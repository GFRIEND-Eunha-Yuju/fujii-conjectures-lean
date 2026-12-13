import Fujii.SharpnessPairComparisons
import Fujii.SharpnessZeroCatalog

/-! # The root-inventory interface for the checked finite sharpness sums

The dyadic endpoints below are the same endpoints used by `finite_pair_bounds`. Their
widths, order and disjointness are checked here. The analytic inputs locate zeros by
Hardy sign changes and count their multiplicities in the closed height window.
-/

noncomputable section
open Set
open Fujii.SharpnessZeroCatalog (betaHardy)
namespace Fujii.SharpnessFine.PairBounds

def catalogLo (i : Fin 1000) : ℝ := ((rowAt i.val).lo : ℝ) / bracketDen (focusAt i)

def catalogHi (i : Fin 1000) : ℝ := (((rowAt i.val).lo + 5 : ℤ) : ℝ) / bracketDen (focusAt i)

theorem catalogInterval_eq (i : Fin 1000) :
    catalogInterval i = Icc (catalogLo i) (catalogHi i) := rfl

theorem catalog_endpoint_bounds (i : Fin 1000) :
    4 ≤ catalogLo i ∧ catalogLo i < catalogHi i ∧ catalogHi i ≤ 1127 := by
  have hg := catalog_geometry_checked i
  simp only [geometryCheck, decide_eq_true_eq] at hg
  have hd := bracketDen_pos (focusAt i)
  refine ⟨(le_div_iff₀ hd).mpr (by exact_mod_cast hg.1), ?_,
    (div_le_iff₀ hd).mpr (by exact_mod_cast hg.2.1)⟩
  apply (div_lt_div_iff_of_pos_right hd).mpr
  exact_mod_cast (show (rowAt i.val).lo < (rowAt i.val).lo + 5 by omega)

private def rowDen (j : ℕ) : ℤ := bracketDen (decide (j < 162))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem adjacent_checked : (List.range 999).all (fun j ↦ decide
    (((rowAt j).lo + 5) * rowDen (j+1) < (rowAt (j+1)).lo * rowDen j)) = true := by
  decide +kernel

private theorem adjacent_lt (i : Fin 999) : catalogHi i.castSucc < catalogLo i.succ := by
  have h := List.all_eq_true.mp adjacent_checked i.val (List.mem_range.mpr i.isLt)
  have hc := of_decide_eq_true h
  apply (div_lt_div_iff₀ (bracketDen_pos (focusAt i.castSucc)) (bracketDen_pos (focusAt i.succ))).mpr
  change (((rowAt i.val).lo + 5 : ℤ) : ℝ) * (rowDen (i.val+1) : ℝ) <
    ((rowAt (i.val+1)).lo : ℝ) * (rowDen i.val : ℝ)
  exact_mod_cast hc

theorem catalog_disjoint : Pairwise (fun i j ↦ Disjoint
    (Ioo (catalogLo i) (catalogHi i)) (Ioo (catalogLo j) (catalogHi j))) := by
  have hmono : StrictMono catalogLo := Fin.strictMono_iff_lt_succ.mpr fun i ↦
    ((catalog_endpoint_bounds i.castSucc).2.1).trans (adjacent_lt i)
  have hgap {i j : Fin 1000} (hij : i < j) : catalogHi i < catalogLo j := by
    have hij' := Fin.lt_def.mp hij
    have hj := j.isLt
    let k : Fin 999 := ⟨i.val, by omega⟩
    have hcast : k.castSucc = i := Fin.ext rfl
    have hsucc : k.succ ≤ j := Fin.le_def.mpr (Nat.succ_le_of_lt hij')
    exact hcast ▸ ((adjacent_lt k).trans_le (hmono.monotone hsucc))
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hti htj
  rcases lt_or_gt_of_ne hij with h | h
  · exact lt_asymm (hti.2.trans (hgap h)) htj.1
  · exact lt_asymm (htj.2.trans (hgap h)) hti.1

private theorem located_roots_of_hardy
    (hsign : ∀ i : Fin 1000, betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0) :
    ∃ root : Fin 1000 ↪ StripZero, ∀ i, (root i).val.im ∈ catalogInterval i := by
  have hb (i : Fin 1000) := catalog_endpoint_bounds i
  obtain ⟨root, hr⟩ := SharpnessZeroCatalog.exists_isolates
    (fun i ↦ ⟨le_trans (by norm_num) (hb i).1, (hb i).2⟩) catalog_disjoint hsign
  exact ⟨root, fun i ↦ ⟨(hr i).2.2.1.le, (hr i).2.2.2.le⟩⟩

/-- The verified finite comparisons applied to the actual analytic windows. -/
theorem window_bounds_of_hardy_and_count (hRH : RH4)
    (hsign : ∀ i : Fin 1000, betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0)
    (hcount : betaZeroCount 0 1127 = 1000) :
    windowAbsolute 20.404423534 ≤ 999999999956549741 / 10^18 ∧
    1000000014745471938 / 10^18 ≤ windowPhase 20.404424091 (betaPhaseOrbit (witness : ℝ)) := by
  obtain ⟨root, hloc⟩ := located_roots_of_hardy hsign
  exact window_bounds_of_catalog hRH root hloc hcount

/-- The finite phase and norm checks, their geometry and the injection are discharged.
The three explicit hypotheses are RH4, Hardy sign changes and the analytic count. -/
theorem alphaStar_interval_of_hardy_and_count (hRH : RH4)
    (hsign : ∀ i : Fin 1000, betaHardy (catalogLo i) * betaHardy (catalogHi i) < 0)
    (hcount : betaZeroCount 0 1127 = 1000) :
    20.404423534 < alphaStar ∧ alphaStar < 20.404424091 := by
  obtain ⟨root, hloc⟩ := located_roots_of_hardy hsign
  exact alphaStar_interval_of_catalog hRH root hloc hcount

end Fujii.SharpnessFine.PairBounds
