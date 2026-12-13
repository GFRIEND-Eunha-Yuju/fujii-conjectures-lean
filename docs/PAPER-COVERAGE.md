# Paper-to-code index

The reference is Ziyu Neroli, [*On the Fujii conjectures*, arXiv:2611.32862v1](https://arxiv.org/abs/2611.32862v1). Names below are relative to `Fujii` unless another namespace is given. [Replay.lean](../scripts/Replay.lean) writes out the principal types against the single import `Fujii`.

## Variables, hypotheses and kernels

`RH4` quantifies over the zeros of `chi4.LFunction` with real part strictly between 0 and 1. The character is `ZMod.χ₄` mapped to the complex numbers. The race uses the direction “1 modulo 4 minus 3 modulo 4”. The change of variables is `X = 1/x`, with `x` tending to zero from the right. See [Basic](../Fujii/Basic.lean), [OriginalConjectures](../Fujii/OriginalConjectures.lean) and [the coefficient identity](../IntroProgress/Equivalences.lean).

`inverseKernel_mellin`, `ofReal_re_inverseKernel` and [inverseKernel_re_pos](../Fujii/KernelPositivity.lean) handle the Mellin symbol, reality and strict positivity. `fractionalRace_one_eq_expRace` identifies order one, and `fractionalRace_one_nat_eq` identifies the positive integer orders at sharpness one. The symbol `criticalOrder` represents $r_c$ and [allScaleOrder](../Fujii/AllScaleOrder.lean) represents $g$. The latter is the infimum of the positive orders for which the race is nonpositive at **every** positive scale.

## Introduction and original limits

| Statement | Declaration and source | Hypotheses or logical form |
| --- | --- | --- |
| Historical unweighted range, $0\lt a\lt 4.19$ | [IntroProgress.fujii_unweighted_equivalence](../IntroProgress/Equivalences.lean) | The limit is equivalent to `RH4`. |
| Order two with the extra factor $\log p$ | [WeightedHistory.historical_weighted_iff](../Fujii/WeightedHistory/Historical.lean) | Both implications, including the weighted converse. |
| Fixed exponential weight | [IntroProgress.exp_limit_iff_RH4_and_le_alphaStar](../IntroProgress/Equivalences.lean) | For any positive exponent, the limit is equivalent to `RH4` together with `a ≤ alphaStar`. |
| Fujii (i) | [original_first_limit_fails_at_45](../Fujii/OriginalLimits.lean) | Unconditional failure of the negative-infinite limit at 45. |
| Fujii (ii) | [original_second_limits](../Fujii/OriginalLimits.lean) | `RH4`, for each positive integer order, without the logarithmic weight. |
| Family of all integer orders | [IntroProgress.all_integer_limits_iff_RH4](../IntroProgress/Equivalences.lean) | The family is equivalent to `RH4`. The converse uses the order-one member. |

## Sections 2 and 3

Each entry in this table takes `RH4` as an explicit hypothesis.

| Paper | Declaration | Conclusion |
| --- | --- | --- |
| Lemma 2.1 | [lemma_two_one](../Fujii.lean) | Strict negativity at the critical exponent for every positive scale, and the strict upper bound $-0.8\sqrt X/(\log X)^2$ for $X\ge 10^6$. |
| Theorem 2.2 | [theorem_two_two](../Fujii.lean) | $10\lt\alpha_*\lt45$, strict sign and divergence through the endpoint, and opposite infinite upper and lower limits above it. |
| Theorem 2.3 | [theorem_two_three](../Fujii/IntegerTheorem.lean) | Sign and divergence at every positive integer order. Complete monotonicity holds exactly from order two onwards. |
| Lemma 3.1 | [fractionalFormula_uniform_compact](../Fujii/FractionalFormula.lean) | Two-term spectral formula, with one error constant and onset for each compact set of positive parameters. The error in the normalized expression is at most $C/y^2$. |
| Lemma 3.2 | [lemma_three_two](../Fujii/CriticalOrder.lean) | Unique positive crossing, continuity and strict increase of the critical order, unbounded oscillation below it, divergence at and above it, and a quantitative endpoint bound. |
| Theorem 3.3 | [theorem_three_three](../Fujii.lean) | $r_c(1)\lt 1/5\lt g(1)$ and equality of the two functions throughout an open interval containing $\alpha_*$. |
| Corollary | [fractionalRace_rescaled_completelyMonotone_iff_allScaleOrder](../Fujii.lean) | For positive $a,r$, complete monotonicity of $z\mapsto -S_{a,r}(z^{-1/a})$ is equivalent to $r\ge1+g(a)$. |

[SmallScaleSaddle.uniform_compact](../Fujii/FractionalSmallScaleAsymptotic.lean) proves the exact saddle estimate used in the discussion of Theorem 3.3. With $z=t^{a/r}$ the main term is

$$a^{1-r}(2\pi)^{(r-1)/2}r^{-1/2}z^{(1-r)/2}e^{-rz}.$$

The relative error tends to zero uniformly on compact subsets of the positive parameter quadrant. `SmallScaleSaddle.mainTerm_pos` gives positivity of the denominator. These kernel results do not require `RH4`.

## Numerical conclusions

* [FifthOrder.fractionalRace_one_fifth_four_gt](../Fujii/FifthOrderWitness.lean) gives $S_{1,1/5}(4)\gt 0.103$ unconditionally. The [negative spectral bound and negative-infinite limit](../Fujii/FifthSpectral.lean) use `RH4`.
* [SharpnessFine.PairBounds.catalogSigns](../Fujii/SharpnessCatalog.lean) checks the 1,000 sign intervals. In the same file, `alphaStar_interval` gives $20.404423534\lt\alpha_*\lt20.404424091$ under `RH4`.
* [Zeta.riemannHypothesisUpTo_1895609](../Zeta/Main.lean) concerns the ordinary Riemann zeta function, with strict height bound 1,895,609. [The prime-count argument](../PrimeRouteReview/FiniteRHJoin.lean) uses the bounded-height result to obtain its lower estimate. No global ordinary RH hypothesis is needed there.

## Section 4

The three open statements are definitions in [OpenQuestions.lean](../Fujii/OpenQuestions.lean). The following partial results indicate exactly where the open questions begin.

1. `OpenQuestions.spectralSharpness` identifies the positive Gamma crossing with `alphaStar`. Under `RH4`, [AbsoluteCrossing](../Fujii/AbsoluteCrossing.lean) proves uniqueness of the positive crossing, places it in $(10,\alpha_*]$ and characterizes the identification by simultaneous alignment of all coefficients at a single point in the closure of the common phase orbit. Existence of such a point remains open.
2. `OpenQuestions.finiteScaleThreshold` identifies the tangency order with $g(1)$. [Tangency.uniqueBoxTangency](../Fujii/TangencyFinal.lean) proves unique existence in the stated box, and `Tangency.derivatives_at_boxTangency` gives the negative order derivative and negative second scale derivative. Both are unconditional. `Tangency.boxTangency_order_le_g_one` proves $r_f\le g(1)$ under `RH4`. Global nonpositivity at that order remains open.
3. `OpenQuestions.thresholdMerger` posits a single merger threshold. Theorem 3.3 establishes local coincidence. The global statement remains open.
