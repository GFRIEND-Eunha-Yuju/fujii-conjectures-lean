import Fujii.SharpnessTopAbel
import Fujii.SharpnessHardySignsBudget

/-! Integer lower bounds for every critical-line prefix at height 1127. One unit of the
fixed-point real-part table covers the analytic error of a certified complex term. -/

open Fujii.SharpnessBetaEuler Fujii.SharpnessHardySigns
namespace Fujii.SharpnessTopAbel

def prefixUnit : ℤ := 16777216

/-- The integer `a` records a lower bound for prefix `n`. The preceding prefixes
retain the two lower bounds needed for horizontal Abel summation. -/
structure PrefixBounds (n : ℕ) (a : ℤ) : Prop where
  current : (a : ℝ) / (prefixUnit : ℝ) ≤ criticalPrefix n
  floorBound : ∀ m, 1 ≤ m → m ≤ n → -(1/8:ℝ) ≤ criticalPrefix m
  lateBound : ∀ m, 1274 ≤ m → m ≤ n → (1/5:ℝ) ≤ criticalPrefix m

theorem prefixBounds_zero : PrefixBounds 0 0 := by
  constructor
  · simp [criticalPrefix, partialSum]
  · omega
  · omega

private def logNode (n : ℕ) (q : ℤ) : Node := ⟨q, weightAt low n⟩

/-- Check the logarithm certificate, one term's lower numerator, and the new partial sum. -/
def checkPrefixStep (n : ℕ) (a q r : ℤ) : Bool :=
  let v := logNode n q
  nodeCheck low n v && decide
    ((r+1)*low.scale ≤ (signedAt low 1127 1 n v).1*prefixUnit ∧
      -prefixUnit ≤ 8*(a+r) ∧ (1274 ≤ n+1 → prefixUnit ≤ 5*(a+r)))

private theorem term_lower (n : ℕ) (v : Node) (r : ℤ) (hlog : nodeCheck low n v = true)
    (hr : (r+1)*low.scale ≤ (signedAt low 1127 1 n v).1*prefixUnit) :
    (r:ℝ)/(prefixUnit:ℝ) ≤ (term (vertical (1/2) 1127) n).re := by
  have disk := checked_term low low_good hlog (p:=1127) (d:=1) (by norm_num) (by norm_num)
  norm_num only [Int.cast_one, Int.cast_ofNat, div_one] at disk
  have err := (Complex.abs_re_le_norm _).trans disk
  rw [Complex.sub_re, abs_le] at err
  change -eps low.termBits ≤ (term (vertical (1/2) 1127) n).re - ((signedAt low 1127 1 n v).1:ℝ)/(low.scale:ℝ) ∧ _ at err
  have scalePos : (0:ℝ) < low.scale := by exact_mod_cast scale_pos low
  have unitPos : (0:ℝ) < prefixUnit := by norm_num [prefixUnit]
  have hr' : ((r:ℝ)+1)/(prefixUnit:ℝ) ≤ ((signedAt low 1127 1 n v).1:ℝ)/(low.scale:ℝ) :=
    (div_le_div_iff₀ unitPos scalePos).mpr (by exact_mod_cast hr)
  have slack : eps low.termBits ≤ 1/(prefixUnit:ℝ) := by norm_num [eps,low,prefixUnit]
  rw [add_div] at hr'
  linarith only [hr',err.1,slack]

private theorem prefix_step_sound {n : ℕ} {a q r : ℤ} (ok : checkPrefixStep n a q r = true)
    (h : PrefixBounds n a) : PrefixBounds (n+1) (a+r) := by
  simp only [checkPrefixStep,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hc,hr,hfloor,hlate⟩ := ok
  have hterm := term_lower n (logNode n q) r hc hr
  have step : criticalPrefix (n+1) = criticalPrefix n + (term (vertical (1/2) 1127) n).re := by
    simp only [criticalPrefix,partialSum,Finset.sum_range_succ,Complex.add_re]
  have current : ((a+r:ℤ):ℝ)/(prefixUnit:ℝ) ≤ criticalPrefix (n+1) := by
    rw [Int.cast_add, add_div,step]; exact add_le_add h.current hterm
  have floor : -(prefixUnit:ℝ) ≤ 8*((a+r:ℤ):ℝ) := by exact_mod_cast hfloor
  constructor
  · exact current
  · intro m hm hm'
    rcases eq_or_lt_of_le hm' with rfl | hlt
    · apply le_trans _ current
      norm_num only [prefixUnit, Int.cast_ofNat] at floor ⊢
      linarith only [floor]
    · exact h.floorBound m hm (by omega)
  · intro m hm hm'
    rcases eq_or_lt_of_le hm' with rfl | hlt
    · have late : (prefixUnit:ℝ) ≤ 5*((a+r:ℤ):ℝ) := by exact_mod_cast hlate hm
      apply le_trans _ current
      norm_num only [prefixUnit, Int.cast_ofNat] at late ⊢
      linarith only [late]
    · exact h.lateBound m hm (by omega)

/-- Certificate slices can be evaluated and replayed independently. Each slice checks
both endpoints, so cuts in the integer table preserve indexing and accumulated error. -/
def checkPrefixSlice (stop : ℕ) (last : ℤ) : ℕ → ℤ → List (ℤ × ℤ) → Bool
  | n, a, [] => decide (n = stop ∧ a = last)
  | n, a, (q,r)::rows => checkPrefixStep n a q r && checkPrefixSlice stop last (n+1) (a+r) rows

theorem prefixSlice_sound {stop n : ℕ} {last a : ℤ} {rows : List (ℤ × ℤ)}
    (ok : checkPrefixSlice stop last n a rows = true) (h : PrefixBounds n a) : PrefixBounds stop last := by
  induction rows generalizing n a with
  | nil =>
    simp only [checkPrefixSlice,decide_eq_true_eq] at ok
    rcases ok with ⟨rfl,rfl⟩; exact h
  | cons v rows ih =>
    rcases v with ⟨q,r⟩
    simp only [checkPrefixSlice,Bool.and_eq_true] at ok
    exact ih ok.2 (prefix_step_sound ok.1 h)

end Fujii.SharpnessTopAbel
