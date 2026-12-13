import Fujii.SharpnessPairRowBounds
import Fujii.SharpnessPairCatalog

/-! # Finite spectral comparisons on the pinned ordinate brackets

All ordinates can vary independently over their full closed brackets. The signed terms
use a single log-scale, the project's integer `SharpnessFine.witness`.
-/

noncomputable section
open Finset
set_option maxRecDepth 8192
namespace Fujii.SharpnessFine.PairBounds

/-- The first 162 entries use the fine phase brackets. -/
def focusAt (i : Fin 1000) : Bool := decide (i.val < 162)

/-- Closed bracket of the indexed positive ordinate. -/
def catalogInterval (i : Fin 1000) : Set ℝ := rowInterval (focusAt i) (rowAt i.val)

theorem catalog_row_checked (i : Fin 1000) : rowCheck (focusAt i) (rowAt i.val) = true := by
  by_cases h : i.val < 162
  · have hi : i.val < headRows.length := head_length.symm ▸ h
    rw [focusAt, decide_eq_true h, rowAt, catalogRows,
      List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
    exact List.all_eq_true.mp head_checked _ (List.getElem_mem hi)
  · have hi : headRows.length ≤ i.val := head_length.symm ▸ Nat.le_of_not_gt h
    have hj : i.val - headRows.length < tailRows.length := by
      rw [head_length, tail_length]
      have h1000 := i.isLt
      omega
    rw [focusAt, decide_eq_false h, rowAt, catalogRows,
      List.getD_append_right _ _ _ _ hi, List.getD_eq_getElem _ _ hj]
    exact List.all_eq_true.mp tail_checked _ (List.getElem_mem hj)

theorem catalog_geometry_checked (i : Fin 1000) :
    geometryCheck (focusAt i) (rowAt i.val) = true := by
  have h := catalog_row_checked i
  simp only [rowCheck, Bool.and_eq_true] at h
  exact h.1.1

/-- Individual certified contributions on the complete bracket of row `i`. -/
theorem catalog_pair_bound (i : Fin 1000) {t : ℝ} (ht : t ∈ catalogInterval i) :
    ‖pairGamma 20.404423534 t‖ ≤ atUnit ((rowAt i.val).lowCap + 200) ∧
    atUnit ((rowAt i.val).highTerm - 200) ≤
      (if i.val < 162 then signedGammaPair 20.404424091 (witness : ℝ) t
       else -‖pairGamma 20.404424091 t‖) := by
  simpa only [focusAt, decide_eq_true_eq] using row_bounds (catalog_row_checked i) ht

private theorem sum_atUnit (f : ℕ → ℤ) (n : ℕ) :
    (∑ i : Fin n, atUnit (f i.val)) = atUnit (isum f n) := by
  simp only [atUnit, isum_eq, Int.cast_sum, ← Finset.sum_div]
  exact congrArg (fun x : ℝ ↦ x / unit) (Fin.sum_univ_eq_sum_range (fun k ↦ (f k : ℝ)) n)

/-- The two rational bounds after charging every row its full error allowance. -/
theorem finite_pair_bounds (t : Fin 1000 → ℝ) (ht : ∀ i, t i ∈ catalogInterval i) :
    (∑ i : Fin 1000, ‖pairGamma 20.404423534 (t i)‖) ≤ 999999999956549741 / 10^18 ∧
    1000000014745471938 / 10^18 ≤
      (∑ i : Fin 1000 with i.val < 162, signedGammaPair 20.404424091 (witness : ℝ) (t i)) -
      (∑ i : Fin 1000 with 162 ≤ i.val, ‖pairGamma 20.404424091 (t i)‖) := by
  have hr (i : Fin 1000) := catalog_pair_bound i (ht i)
  have lo : (∑ i : Fin 1000, ‖pairGamma 20.404423534 (t i)‖) ≤
      ∑ i : Fin 1000, atUnit ((rowAt i.val).lowCap + 200) :=
    Finset.sum_le_sum fun i _ ↦ (hr i).1
  have hi : (∑ i : Fin 1000, atUnit ((rowAt i.val).highTerm - 200)) ≤
      ∑ i : Fin 1000, if i.val < 162 then signedGammaPair 20.404424091 (witness : ℝ) (t i)
        else -‖pairGamma 20.404424091 (t i)‖ :=
    Finset.sum_le_sum fun i _ ↦ (hr i).2
  rw [sum_atUnit (fun k ↦ (rowAt k).lowCap + 200), low_sum_checked] at lo
  rw [sum_atUnit (fun k ↦ (rowAt k).highTerm - 200), high_sum_checked, Finset.sum_ite] at hi
  simp only [not_lt, Finset.sum_neg_distrib, ← sub_eq_add_neg] at hi
  exact ⟨by simpa only [atUnit, unit, Int.cast_ofNat, Int.cast_pow] using lo,
    by simpa only [atUnit, unit, Int.cast_ofNat, Int.cast_pow] using hi⟩

/-- The strict comparisons required by the existing finite-pair endpoint theorem. -/
theorem finite_pair_checks (t : Fin 1000 → ℝ) (ht : ∀ i, t i ∈ catalogInterval i) :
    (∑ i : Fin 1000, ‖pairGamma 20.404423534 (t i)‖) < 1 - 4 / 10^11 ∧
    1 + 1 / 10^8 <
      (∑ i : Fin 1000 with i.val < 162, signedGammaPair 20.404424091 (witness : ℝ) (t i)) -
      (∑ i : Fin 1000 with 162 ≤ i.val, ‖pairGamma 20.404424091 (t i)‖) := by
  obtain ⟨hl, hu⟩ := finite_pair_bounds t ht
  exact ⟨lt_of_le_of_lt hl (by norm_num), lt_of_lt_of_le (by norm_num) hu⟩

private theorem located_mem_window (hRH : RH4) {i : Fin 1000} {z : StripZero}
    (hz : z.val.im ∈ catalogInterval i) : z ∈ positiveWindow := by
  have h := geometry_bounds (catalog_geometry_checked i) hz
  rw [positiveWindow_eq_stripZerosIn hRH, mem_stripZerosIn, Set.mem_Icc]
  exact ⟨le_trans (by norm_num) h.1, h.2.1⟩

/-- Bounds for the actual window once the analytic inventory is identified. The count
is with multiplicity, as used in `window_bounds_of_isolates`. -/
theorem window_bounds_of_catalog (hRH : RH4) (root : Fin 1000 ↪ StripZero)
    (hloc : ∀ i, (root i).val.im ∈ catalogInterval i) (hcount : betaZeroCount 0 1127 = 1000) :
    windowAbsolute 20.404423534 ≤ 999999999956549741 / 10^18 ∧
    1000000014745471938 / 10^18 ≤ windowPhase 20.404424091 (betaPhaseOrbit (witness : ℝ)) := by
  obtain ⟨hl, hu⟩ := finite_pair_bounds (fun i ↦ (root i).val.im) hloc
  obtain ⟨he, hb⟩ := window_bounds_of_isolates hRH root (fun i ↦ located_mem_window hRH (hloc i))
    hcount (by norm_num : (0 : ℝ) < 20.404423534) (by norm_num : (0 : ℝ) < 20.404424091)
    (witness : ℝ) 162
  exact ⟨he.trans_le hl, hu.trans hb⟩

/-- The two spectral comparisons are discharged for the pinned brackets. -/
theorem alphaStar_interval_of_catalog (hRH : RH4) (root : Fin 1000 ↪ StripZero)
    (hloc : ∀ i, (root i).val.im ∈ catalogInterval i) (hcount : betaZeroCount 0 1127 = 1000) :
    20.404423534 < alphaStar ∧ alphaStar < 20.404424091 := by
  obtain ⟨hl, hu⟩ := finite_pair_checks (fun i ↦ (root i).val.im) hloc
  exact alphaStar_interval_of_isolate_checks hRH root (fun i ↦ located_mem_window hRH (hloc i))
    hcount hl hu

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem signed_head_ticks :
    isum (fun k ↦ if k < 162 then (rowAt k).highTerm - 200 else 0) 1000 =
      1000000018186750400 := by decide +kernel

/-- The first 162 signed terms and the remaining 838 norms at the upper endpoint.
Each ordinate ranges over its closed bracket and every signed term uses `witness`. -/
theorem finite_signed_parts (t : Fin 1000 → ℝ) (ht : ∀ i, t i ∈ catalogInterval i) :
    1000000018186750400 / 10^18 ≤
      (∑ i : Fin 1000 with i.val < 162, signedGammaPair 20.404424091 (witness : ℝ) (t i)) ∧
    (∑ i : Fin 1000 with 162 ≤ i.val, ‖pairGamma 20.404424091 (t i)‖) ≤
      3441278462 / 10^18 := by
  let term (i : Fin 1000) := atUnit ((rowAt i.val).highTerm - 200)
  have head : (∑ i : Fin 1000 with i.val < 162, term i) = 1000000018186750400 / 10^18 := calc
    _ = ∑ i : Fin 1000, atUnit (if i.val < 162 then (rowAt i.val).highTerm - 200 else 0) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.val < 162
      · simp only [ite_eq_left hi, term]
      · simp only [ite_eq_right hi, atUnit, Int.cast_zero, zero_div]
    _ = _ := by
      rw [sum_atUnit (fun k ↦ if k < 162 then (rowAt k).highTerm - 200 else 0), signed_head_ticks]
      norm_num [atUnit, unit]
  have total : (∑ i : Fin 1000, term i) = 1000000014745471938 / 10^18 := by
    dsimp only [term]
    rw [sum_atUnit (fun k ↦ (rowAt k).highTerm - 200), high_sum_checked]
    norm_num [atUnit, unit]
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 1000 ↦ i.val < 162) term
  rw [head, total] at split
  simp only [not_lt] at split
  have hs : (∑ i : Fin 1000 with i.val < 162, term i) ≤
      ∑ i : Fin 1000 with i.val < 162, signedGammaPair 20.404424091 (witness : ℝ) (t i) := by
    apply Finset.sum_le_sum
    intro i hi
    simpa only [term, ite_eq_left (Finset.mem_filter.mp hi).2] using (catalog_pair_bound i (ht i)).2
  have hn : (∑ i : Fin 1000 with 162 ≤ i.val, term i) ≤
      ∑ i : Fin 1000 with 162 ≤ i.val, -‖pairGamma 20.404424091 (t i)‖ := by
    apply Finset.sum_le_sum
    intro i hi
    simpa only [term, ite_eq_right (Nat.not_lt.mpr (Finset.mem_filter.mp hi).2)] using
      (catalog_pair_bound i (ht i)).2
  rw [head] at hs
  rw [Finset.sum_neg_distrib] at hn
  exact ⟨hs, by linarith only [split, hn]⟩

end Fujii.SharpnessFine.PairBounds
