import Fujii.FiniteRace

/-! Reflection for the finite prime counts in Lemma 2.1. A successful scan
fixes the terminal count, a pointwise lower bound and the exact deficit sum.
The right endpoint of each segment is excluded. -/
namespace Fujii.FiniteRace

def debtBefore (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (1 - delta k).toNat

theorem debtBefore_succ (n : ℕ) : debtBefore (n+1) = debtBefore n + (1 - delta n).toNat :=
  Finset.sum_range_succ ..

/-- Check each lower bound and accumulate the exact positive part of `1 − Δ`. -/
def scan (lb : ℤ) (n : ℕ) (d : ℤ) (cost : ℕ) : ℕ → Option (ℤ × ℕ)
  | 0 => some (d, cost)
  | k+1 =>
    let next := d + fastStep n
    if lb ≤ next then scan lb (n+1) next (cost + (1-next).toNat) k else none

/-- Counts are conditional only on the incoming integer value at this cut.
The first segment starts at zero, where `before_zero` discharges that input. -/
def Segment (lo hi : ℕ) (d e lb : ℤ) (cost : ℕ) : Prop :=
  before lo = d → before hi = e ∧
    (∀ n, lo ≤ n → n < hi → lb ≤ delta n) ∧ debtBefore hi = debtBefore lo + cost

private theorem scan_sound (lb : ℤ) (k n : ℕ) (d e : ℤ) (cost total : ℕ)
    (hr : n+k ≤ 3000001) (hd : before n = d) (hs : scan lb n d cost k = some (e,total)) :
    before (n+k) = e ∧ (∀ i, n ≤ i → i < n+k → lb ≤ delta i) ∧
    debtBefore (n+k) + cost = debtBefore n + total := by
  induction k generalizing n d cost with
  | zero =>
    simp only [scan, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl,rfl⟩ := hs
    simp [hd]
    omega
  | succ k ih =>
    have hx : d + fastStep n = before (n+1) := by rw [fastStep_spec (by omega), before_succ, hd]
    simp only [scan, hx] at hs
    split_ifs at hs with h
    obtain ⟨he, hl, hc⟩ := ih (n+1) _ _ (by omega) rfl hs
    have heq : n+(k+1) = n+1+k := by omega
    rw [heq]
    refine ⟨he, ?_, ?_⟩
    · intro i hni hin
      rcases eq_or_lt_of_le hni with rfl | hi
      · exact h
      · exact hl _ (by omega) hin
    · rw [debtBefore_succ] at hc
      change debtBefore (n+1+k) + (cost + (1-delta n).toNat) = _ at hc
      omega

theorem segment_of_scan {lo hi : ℕ} {d e lb : ℤ} {cost : ℕ}
    (hlo : lo ≤ hi) (hhi : hi ≤ 3000001)
    (hs : scan lb lo d 0 (hi-lo) = some (e,cost)) : Segment lo hi d e lb cost := by
  intro hd
  have h := scan_sound lb (hi-lo) lo d e 0 cost (by omega) hd hs
  simpa [Nat.add_sub_of_le hlo] using h

theorem segment_join {lo mid hi : ℕ} {d e f lb : ℤ} {u v : ℕ}
    (h : Segment lo mid d e lb u) (k : Segment mid hi e f lb v) :
    Segment lo hi d f lb (u+v) := by
  intro hd
  obtain ⟨he, hL, hC⟩ := h hd
  obtain ⟨hf, kL, kC⟩ := k he
  refine ⟨hf, ?_, by omega⟩
  intro n h1 h2
  by_cases h3 : n < mid
  · exact hL n h1 h3
  · exact kL n (by omega) h2

end Fujii.FiniteRace
