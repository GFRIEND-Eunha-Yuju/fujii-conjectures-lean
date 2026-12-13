import Fujii.TangencyMeshPrimeLogs00
import Fujii.TangencyMeshPrimeLogs01
import Fujii.TangencyMeshPrimeLogs02
import Fujii.TangencyMeshPrimeLogs03
import Fujii.TangencyMeshPrimeLogs04
import Fujii.TangencyMeshPrimeLogs05
import Fujii.TangencyMeshPrimeLogs06
import Fujii.TangencyMeshPrimeLogs07
import Fujii.TangencyMeshPrimeStrips00
import Fujii.TangencyMeshPrimeStrips01
import Fujii.TangencyMeshPrimeStrips02
import Fujii.TangencyMeshPrimeStrips03
import Fujii.TangencyMeshPrimeStrips04
import Fujii.TangencyMeshPrimeStrips05
import Fujii.TangencyMeshPrimeStrips06
import Fujii.TangencyMeshPrimeStrips07
open Fujii.SharpnessHardySigns (point)

namespace Fujii.Tangency.MeshPrimes

private theorem logs_append {l r : List Seed}
    (hl : ∀ s ∈ l, LogOK s.prime s.logNum) (hr : ∀ s ∈ r, LogOK s.prime s.logNum) :
    ∀ s ∈ l ++ r, LogOK s.prime s.logNum := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact hl s h
  · exact hr s h

theorem seeds_logOK : ∀ r ∈ seeds, LogOK r.prime r.logNum :=
  logs_append (logs_append (logs_append (logs_append (logs_append (logs_append
    (logs_append logs00 logs01) logs02) logs03) logs04) logs05) logs06) logs07

theorem strips_verified (k : Fin 48) : verifyStrip seeds anchors table k = true := by
  fin_cases k
  · exact strip00
  · exact strip01
  · exact strip02
  · exact strip03
  · exact strip04
  · exact strip05
  · exact strip06
  · exact strip07
  · exact strip08
  · exact strip09
  · exact strip10
  · exact strip11
  · exact strip12
  · exact strip13
  · exact strip14
  · exact strip15
  · exact strip16
  · exact strip17
  · exact strip18
  · exact strip19
  · exact strip20
  · exact strip21
  · exact strip22
  · exact strip23
  · exact strip24
  · exact strip25
  · exact strip26
  · exact strip27
  · exact strip28
  · exact strip29
  · exact strip30
  · exact strip31
  · exact strip32
  · exact strip33
  · exact strip34
  · exact strip35
  · exact strip36
  · exact strip37
  · exact strip38
  · exact strip39
  · exact strip40
  · exact strip41
  · exact strip42
  · exact strip43
  · exact strip44
  · exact strip45
  · exact strip46
  · exact strip47

set_option maxRecDepth 32768 in
theorem seeds_rotorCheck : seeds.all rotorCheck = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 24000000 in
theorem primes_test : (seeds.map Seed.prime).all (fun p => decide (p ∈ Certificate.primes)) = true := by
  decide +kernel

theorem seeds_mem_primes {r : Seed} (hr : r ∈ seeds) : r.prime ∈ Certificate.primes :=
  of_decide_eq_true (List.all_eq_true.mp primes_test _ (List.mem_map_of_mem hr))

private theorem seedPrimes_nodup : (seeds.map Seed.prime).Nodup := by decide +kernel

theorem seeds_length : seeds.length = 96 := by decide +kernel

private theorem seedPrimes_toFinset : (seeds.map Seed.prime).toFinset = Certificate.primes := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    have ⟨r, hr, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact he ▸ seeds_mem_primes hr
  · rw [Certificate.primes_card, List.toFinset_card_of_nodup seedPrimes_nodup,
      List.length_map, seeds_length]

theorem seeds_order : seeds.map Seed.prime = Certificate.primes.sort := by
  rw [← seedPrimes_toFinset]
  symm
  apply (List.toFinset_sort (fun x y : ℕ => x ≤ y) seedPrimes_nodup).mpr
  decide +kernel

theorem anchor_zero : anchors[0]! = seeds.map (fun r ↦ initial r.prime) := by decide +kernel

private theorem sum_toFinset_of_nodup (l : List ℕ) (f : ℕ → ℂ) (hl : l.Nodup) :
    (l.map f).sum = ∑ p ∈ l.toFinset, f p := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hl
    have hn : p ∉ l.toFinset := fun hm => hnot (List.mem_toFinset.mp hm)
    rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hn, ih htail]

private theorem weighted_sum (j : ℕ) :
    (seeds.map fun r => term r.prime j).sum = polynomial j := by
  rw [polynomial_eq_terms, ← seedPrimes_toFinset, ← sum_toFinset_of_nodup _ _ seedPrimes_nodup,
    List.map_map]
  rfl

/-- The finite signed prime polynomial at every head node, rounded with denominator `10^24`. -/
theorem polynomial_headCenter_error (j : ℕ) (hj : j < 1536) :
    ‖polynomial j - point (headCenter j) (10^24)‖ ≤ 1000/(10:ℝ)^24 := by
  have hc : ∀ r ∈ seeds, rotorCheck r = true := List.all_eq_true.mp seeds_rotorCheck
  have h1 := total_live_error seeds j fun r hr => ⟨seeds_mem_primes hr, seeds_logOK r hr, hc r hr⟩
  rw [weighted_sum, seeds_length] at h1
  have h2 := output_error (live seeds j)
  have h3 : headCenter j = output (live seeds j) := head_lookup anchor_zero strips_verified j hj
  rw [h3]
  have hj' : (j : ℝ) ≤ 1536 := by exact_mod_cast hj.le
  calc
    _ ≤ ‖polynomial j - point (total (live seeds j)) scale‖ +
        ‖point (total (live seeds j)) scale - point (output (live seeds j)) (10^24)‖ := by rw [← sub_add_sub_cancel (polynomial j) (point (total (live seeds j)) scale)]; exact norm_add_le _ _
    _ ≤ (96:ℝ)*termBudget j + 2/(10:ℝ)^24 := by simpa only [Nat.cast_ofNat] using add_le_add h1 h2
    _ ≤ _ := by norm_num [termBudget, scale]; linarith only [hj']

#print axioms polynomial_headCenter_error
end Fujii.Tangency.MeshPrimes
