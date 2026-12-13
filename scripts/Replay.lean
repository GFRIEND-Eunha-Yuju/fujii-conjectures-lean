import Fujii

open Set Filter
open Fujii

/-! Statement checks and axiom reports for the public import. Run with `python3 scripts/verify.py`. -/

example (hRH : RH4) :
    (∀ X > 0, expRace alphaStar X < 0) ∧
      (∀ X : ℝ, (10 : ℝ)^6 ≤ X → expRace alphaStar X < -0.8 * Real.sqrt X / (Real.log X)^2) :=
  lemma_two_one hRH

example (hRH : RH4) :
    alphaStar ∈ Ioo 10 45 ∧
      (∀ a > 0, a ≤ alphaStar →
        (∀ X > 0, expRace a X < 0) ∧ Tendsto (expRace a) atTop atBot) ∧
      (∀ a > alphaStar,
        limsup (fun X ↦ (expRace a X : EReal)) atTop = ⊤ ∧
          liminf (fun X ↦ (expRace a X : EReal)) atTop = ⊥) :=
  theorem_two_two hRH

example (hRH : RH4) :
    (criticalOrder 1 < 1/5 ∧ 1/5 < allScaleOrder 1) ∧
      ∃ l u : ℝ, 0 < l ∧ l < alphaStar ∧ alphaStar < u ∧
        ∀ a ∈ Ioo l u, allScaleOrder a = criticalOrder a :=
  theorem_three_three hRH

example (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    CompletelyMonotone (fun z : ℝ ↦ -fractionalRace a r (z ^ (-1 / a))) ↔
      1 + allScaleOrder a ≤ r :=
  fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder hRH ha hr

example : SharpnessFine.PairBounds.SignSpan 0 1000 :=
  SharpnessFine.PairBounds.catalogSigns

example (hRH : RH4) :
    20.404423534 < alphaStar ∧ alphaStar < 20.404424091 :=
  SharpnessFine.PairBounds.alphaStar_interval hRH

example : SharpnessTopAbel.PrefixBounds 1418 (3695658) :=
  SharpnessTopAbel.criticalPrefixBounds

example : Fujii.betaZeroCount 0 1127 = 1000 :=
  SharpnessZeroCount.betaZeroCount_1127

#check Tangency.BlockInterval.integerBudgets
#check Tangency.BlockInterval.lineComparisons_of_lowBlocks

#print axioms Fujii.lemma_two_one
#print axioms Fujii.theorem_two_two
#print axioms Fujii.theorem_three_three
#print axioms Fujii.fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder
#print axioms Fujii.SharpnessFine.PairBounds.catalogSigns
#print axioms Fujii.SharpnessFine.PairBounds.alphaStar_interval
#print axioms Fujii.SharpnessTopAbel.criticalPrefixBounds
#print axioms Fujii.SharpnessZeroCount.betaZeroCount_1127
#print axioms Fujii.Tangency.BlockInterval.integerBudgets
#print axioms Fujii.Tangency.BlockInterval.lineComparisons_of_lowBlocks

open scoped Topology

example (hRH : RH4) {k : ℕ} (hk : 1 ≤ k) :
    (∀ X > 0, race (integerKernel k) X < 0) ∧
    Tendsto (race (integerKernel k)) atTop atBot ∧
    (CompletelyMonotone (integerObservable k) ↔ 2 ≤ k) :=
  theorem_two_three hRH hk

example (hRH : RH4) {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    (hpos : S ⊆ Ioi 0 ×ˢ Ioi 0) :
    ∃ C > 0, ∃ Y : ℝ, ∀ y ≥ Y, ∀ q ∈ S,
      ‖((y * Real.exp (-y/2) : ℝ) : ℂ) * fractionalRace q.1 q.2 (Real.exp y) -
        (spectralProfile q.1 q.2 (1/2) y -
          deriv (fun σ : ℝ ↦ spectralProfile q.1 q.2 σ y) (1/2) / (y : ℂ))‖ ≤ C / y^2 :=
  fractionalFormula_uniform_compact hRH hS hpos

example (hRH : RH4) :
    ContinuousOn criticalOrder (Ioi 0) ∧ StrictMonoOn criticalOrder (Ioi 0) ∧
    ∀ a > 0, (∃! r : ℝ, 0 < r ∧ normalizedRaceSup a r = 0) ∧
      (0 < criticalOrder a ∧ normalizedRaceSup a (criticalOrder a) = 0) ∧
      (∀ r ∈ Ioo 0 (criticalOrder a), ∀ X₀ B : ℝ,
        (∃ X > X₀, B < fractionalRace a r X) ∧
        (∃ X > X₀, fractionalRace a r X < -B)) ∧
      (∀ r > 0, Tendsto (fractionalRace a r) atTop atBot ↔ criticalOrder a ≤ r) ∧
      (∃ c > 0, ∀ᶠ X : ℝ in atTop,
        fractionalRace a (criticalOrder a) X ≤ -c * Real.sqrt X / (Real.log X)^2) :=
  lemma_three_two hRH

example (K : ℝ → ℝ) (x : ℝ) : originalPrimeSum K x = race K (1 / x) :=
  originalPrimeSum_eq_race K x
example {f : ℝ → ℝ} :
    Tendsto (fun x : ℝ ↦ f (1 / x)) (𝓝[>] 0) atBot ↔ Tendsto f atTop atBot :=
  tendsto_inverseScale_iff
example : ¬ Tendsto (originalPrimeSum (fun t ↦ Real.exp (-(t ^ (45 : ℝ))))) (𝓝[>] 0) atBot :=
  original_first_limit_fails_at_45
example (hRH : RH4) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (originalPrimeSum (integerKernel k)) (𝓝[>] 0) atBot := original_second_limits hRH hk

open Fujii.IntroProgress
example (K : ℝ → ℝ) : characterPrimeSum K = originalPrimeSum K := characterPrimeSum_eq_original K
example {a : ℝ} (ha : 0 < a) :
    Tendsto (characterPrimeSum (expKernel a)) (𝓝[>] (0 : ℝ)) atBot ↔ RH4 ∧ a ≤ alphaStar :=
  exp_limit_iff_RH4_and_le_alphaStar ha
example {a : ℝ} (ha : 0 < a) (ht : a ≤ 10) :
    Tendsto (characterPrimeSum (expKernel a)) (𝓝[>] (0 : ℝ)) atBot ↔ RH4 :=
  exp_limit_iff_RH4_of_le_ten ha ht
example {a : ℝ} (ha : 0 < a)
    (h : Tendsto (originalPrimeSum (expKernel a)) (𝓝[>] (0 : ℝ)) atBot) : RH4 :=
  RH4_of_original_exp_limit ha h
example {a : ℝ} (ha : a ∈ Ioo 0 4.19) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, if n.Prime ∧ 2 < n then
      ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * Real.exp (-((x*n)^a)) else 0)
      (𝓝[>] (0 : ℝ)) atBot ↔
    ∀ s : ℂ, 0 < s.re → s.re < 1 → chi4.LFunction s = 0 → s.re = 1/2 :=
  fujii_unweighted_equivalence ha
example : (∀ k : ℕ, 1 ≤ k →
    Tendsto (characterPrimeSum (integerKernel k)) (𝓝[>] (0 : ℝ)) atBot) ↔ RH4 :=
  all_integer_limits_iff_RH4

example : (103/1000 : ℝ) < fractionalRace 1 (1/5) 4 := FifthOrder.fractionalRace_one_fifth_four_gt
example (hRH : RH4) : normalizedRaceSup 1 (1/5) < -0.013 := normalizedRaceSup_fifth_lt hRH
example (hRH : RH4) : Tendsto (fractionalRace 1 (1/5)) atTop atBot :=
  fractionalRace_one_fifth_tendsto_atBot hRH
example {a X : ℝ} (ha : 0 < a) (hX : 0 < X) : fractionalRace a 1 X = expRace a X :=
  fractionalRace_one_eq_expRace ha hX
example {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) :
    fractionalRace 1 (k : ℝ) X = race (integerKernel k) X := fractionalRace_one_nat_eq hk hX

example (hRH : RH4) : ∃! a : ℝ, 0 < a ∧ OpenQuestions.gammaEquation a :=
  AbsoluteCrossing.existsUnique_positive_gammaEquation hRH
example (hRH : RH4) {a : ℝ} (ha : 0 < a) (he : OpenQuestions.gammaEquation a) :
    10 < a ∧ a ≤ alphaStar := AbsoluteCrossing.bounds_of_gammaEquation hRH ha he
example (hRH : RH4) : OpenQuestions.spectralSharpness ↔ ∃ u ∈ betaOrbitClosure, ∀ z : StripZero,
    (normalizedPhaseCoefficients alphaStar 1 z * (u z : ℂ)).re =
      ‖normalizedPhaseCoefficients alphaStar 1 z‖ :=
  AbsoluteCrossing.spectralSharpness_iff_phase_alignment hRH
example : ∃! p : ℝ × ℝ, OpenQuestions.tangencyInBox p := Tangency.uniqueBoxTangency
example {p : ℝ × ℝ} (hp : OpenQuestions.tangencyInBox p) :
    deriv (fun q ↦ fractionalRace 1 q p.2) p.1 < 0 ∧
      deriv (deriv (fractionalRace 1 p.1)) p.2 < 0 := Tangency.derivatives_at_boxTangency hp
example (hRH : RH4) {p : ℝ × ℝ} (hp : OpenQuestions.tangencyInBox p) :
    p.1 ≤ allScaleOrder 1 := Tangency.boxTangency_order_le_g_one hRH hp
example : RiemannHypothesisUpTo 1895609 := Zeta.riemannHypothesisUpTo_1895609

#print axioms Fujii.theorem_two_three
#print axioms Fujii.fractionalFormula_uniform_compact
#print axioms Fujii.lemma_three_two
#print axioms Fujii.originalPrimeSum_eq_race
#print axioms Fujii.tendsto_inverseScale_iff
#print axioms Fujii.original_first_limit_fails_at_45
#print axioms Fujii.original_second_limits
#print axioms Fujii.IntroProgress.characterPrimeSum_eq_original
#print axioms Fujii.IntroProgress.exp_limit_iff_RH4_and_le_alphaStar
#print axioms Fujii.IntroProgress.exp_limit_iff_RH4_of_le_ten
#print axioms Fujii.IntroProgress.RH4_of_original_exp_limit
#print axioms Fujii.IntroProgress.fujii_unweighted_equivalence
#print axioms Fujii.IntroProgress.all_integer_limits_iff_RH4
#print axioms Fujii.FifthOrder.fractionalRace_one_fifth_four_gt
#print axioms Fujii.normalizedRaceSup_fifth_lt
#print axioms Fujii.fractionalRace_one_fifth_tendsto_atBot
#print axioms Fujii.fractionalRace_one_eq_expRace
#print axioms Fujii.fractionalRace_one_nat_eq
#print axioms Fujii.AbsoluteCrossing.existsUnique_positive_gammaEquation
#print axioms Fujii.AbsoluteCrossing.bounds_of_gammaEquation
#print axioms Fujii.AbsoluteCrossing.spectralSharpness_iff_phase_alignment
#print axioms Fujii.Tangency.uniqueBoxTangency
#print axioms Fujii.Tangency.derivatives_at_boxTangency
#print axioms Fujii.Tangency.boxTangency_order_le_g_one
#print axioms Zeta.riemannHypothesisUpTo_1895609

example {P : Set (ℝ × ℝ)} (hP : IsCompact P) (hpos : P ⊆ Ioi 0 ×ˢ Ioi 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∀ p ∈ P, ∀ t ≥ T,
      let z := t^(p.1/p.2)
      |(inverseKernel p.1 p.2 t).re /
        (p.1^(1-p.2) * (2*Real.pi)^((p.2-1)/2) * p.2^(-(1:ℝ)/2) *
          z^((1-p.2)/2) * Real.exp (-p.2*z)) - 1| < ε :=
  SmallScaleSaddle.uniform_compact hP hpos hε

#print axioms Fujii.SmallScaleSaddle.uniform_compact
#print axioms Fujii.SmallScaleSaddle.mainTerm_pos
#print axioms Fujii.ofReal_re_inverseKernel

example : RH4 ↔ Tendsto (fun x : ℝ ↦ ∑' n : ℕ, if n.Prime ∧ 2 < n then
    ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) * Real.log n * integerKernel 2 (x*n)
    else 0) (𝓝[>] (0 : ℝ)) atBot := WeightedHistory.historical_weighted_iff
example {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    0 < (inverseKernel a r x).re := inverseKernel_re_pos ha hr hx

#print axioms Fujii.WeightedHistory.historical_weighted_iff
#print axioms Fujii.WeightedHistory.RH4_of_printed_weighted_limit
#print axioms Fujii.WeightedHistory.printed_weighted_limit_of_RH4
#print axioms Fujii.inverseKernel_re_pos
#print axioms Fujii.inverseKernel_mellin
