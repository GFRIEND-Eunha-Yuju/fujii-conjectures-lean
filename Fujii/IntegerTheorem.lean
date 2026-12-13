import TenProgress.AllScales

/-! # Integer-order sign and complete monotonicity
The all-scale order-one input comes from the verified sharpness-ten sign and
positive stable averaging. It does not use the effective critical-exponent bound.
-/

open Filter
namespace Fujii

/-- Theorem 2.3 of *On the Fujii conjectures*. -/
theorem theorem_two_three (hRH : RH4) {k : ℕ} (hk : 1 ≤ k) :
    (∀ X > 0, race (integerKernel k) X < 0) ∧ Tendsto (race (integerKernel k)) atTop atBot ∧
    (CompletelyMonotone (integerObservable k) ↔ 2 ≤ k) :=
  TenProgress.theorem_two_three hRH hk

end Fujii
