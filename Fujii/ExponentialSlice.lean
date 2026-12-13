import Fujii.CriticalOrder
import Fujii.SharpnessTen
import Fujii.IntegerConsequences
import Fujii.IntegerIdentification

/-! The exponential and integer slices in §§2.1–2.2 of Neroli's paper. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Fujii

/-- At order one the inverse Mellin kernel gives the exponential prime race at each positive scale. -/
theorem fractionalRace_one_eq_expRace {a X : ℝ} (ha : 0 < a) (hX : 0 < X) :
    fractionalRace a 1 X = expRace a X := by
  unfold fractionalRace expRace race
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [primeCoeff]
  | succ n =>
    dsimp only
    have hx : 0 < ((n+1 : ℕ) : ℝ) / X := div_pos (by positivity) hX
    rw [inverseKernel, mellinInv_symbol_one ha one_pos hx, Complex.ofReal_re]

/-- The recursive kernel and the fractional kernel give the same prime sum at each integer order. -/
theorem fractionalRace_one_nat_eq {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) :
    fractionalRace 1 (k : ℝ) X = race (integerKernel k) X := by
  unfold fractionalRace race
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [primeCoeff]
  | succ n =>
    dsimp only
    have hx : 0 < ((n+1 : ℕ) : ℝ) / X := div_pos (by positivity) hX
    rw [inverseKernel_one_nat_eq_integerKernel hk hx, Complex.ofReal_re]

/-- The spectral upper bound at ten applies at every smaller positive exponent. -/
theorem peak_order_one_lt_of_le_ten (hRH : RH4) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 10) :
    normalizedRaceSup a 1 < -(1/250 : ℝ) :=
  ((peak_strictMono_sharpness hRH one_pos).monotoneOn ha (by norm_num) ha').trans_lt
    (normalizedRaceSup_ten_lt_neg_one_div_250 hRH)

/-- On the entire interval `(0,10]` the exponential race diverges to negative infinity. -/
theorem expRace_tendsto_atBot_of_le_ten (hRH : RH4) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 10) :
    Tendsto (expRace a) atTop atBot := by
  have hneg := (peak_order_one_lt_of_le_ten hRH ha ha').trans (by norm_num : -(1/250 : ℝ) < 0)
  exact (fractionalRace_tendsto_atBot_of_normalized_neg hRH ha one_pos hneg).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hX => fractionalRace_one_eq_expRace ha hX)

/-- The divergence assertion of Theorem 2.3 for every integer order, under `RH4`. -/
theorem integerRace_tendsto_atBot (hRH : RH4) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (race (integerKernel k)) atTop atBot :=
  integerRace_tendsto_atBot_of_orderOne (expRace_tendsto_atBot_of_le_ten hRH one_pos (by norm_num)) k hk

/-- The one remaining all-scale input in this assembly is the strict sign of the first-order prime sum. -/
theorem theorem_two_three_of_expRace_neg (hRH : RH4) (hsign : ∀ X > 0, expRace 1 X < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ X > 0, race (integerKernel k) X < 0) ∧ Tendsto (race (integerKernel k)) atTop atBot ∧
      (CompletelyMonotone (integerObservable k) ↔ 2 ≤ k) := by
  apply integerTheorem_two_three_of_orderOne _ _ k hk
  · intro x hx
    simpa only [integerObservable, integerRace_one, neg_pos] using hsign (1/x) (one_div_pos.mpr hx)
  · exact (integerObservable_tendsto_zeroRight_iff 1).2 (integerRace_tendsto_atBot hRH le_rfl)

end Fujii
