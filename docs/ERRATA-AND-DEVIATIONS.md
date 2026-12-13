# Errata and deviations from v1

The reference is [*On the Fujii conjectures*, arXiv:2611.32862v1](https://arxiv.org/abs/2611.32862v1). We propose no correction to the six numbered statements. Here are the main differences in the proofs.

## Section 2

* **Lemma 2.1.** The paper uses Dusart's two-term lower bound for $\pi(t)$ from $t=599$ onward. [FourFifths](../PrimeRouteReview/FourFifths.lean) keeps the coefficient one on the certified initial range and the eventual tail. On a bounded intermediate interval the proof only needs $t/\log t+(4/5)t/(\log t)^2$. [FiniteRHJoin](../PrimeRouteReview/FiniteRHJoin.lean) supplies this bound from a finite-height theorem for ordinary zeta. [The public proof](../Fujii.lean) applies [Zeta.Main](../Zeta/Main.lean) and retains `RH4` for the conductor-four L-function. In the [upstream definition](../Zeta/Zeros/RiemannHypothesisUpTo/Basic.lean), the quantified region is the full band $|\operatorname{Im}s|<T$ with the stated exclusions. The equation $\operatorname{Re}s=1/2$ is the conclusion.
* **The limit at 45.** [OriginalLimits](../Fujii/OriginalLimits.lean) applies the converse for every positive exponent directly to the assumed limit. [LandauConverse](../Fujii/LandauConverse.lean) also proves the contradiction by stable averaging down to exponent one, as in the paragraph following Theorem 2.2.
* **Theorem 2.3.** [The integer-order proof](../Fujii/IntegerTheorem.lean) derives the sign at order one by positive averaging from sharpness ten. This avoids dependence on the fine enclosure of the critical exponent. For failure of complete monotonicity at order one the paper uses the negative mass at five and uniqueness of the Laplace transform. [OrderOneWitness](../Fujii/OrderOneWitness.lean) proves the explicit inequality $F_1^{(16)}(16\log(5/4))<0$.

## Section 3

* **Theorem 3.3 at order one fifth.** The paper estimates the spectral sum using the Guinand–Weil formula. [FifthSpectral](../Fujii/FifthSpectral.lean) majorizes the Gamma weight by a linear combination of five Hadamard kernels and evaluates the corresponding logarithmic derivatives at $1,5,15,25,29$. The sum counts zeros with analytic multiplicity.
* **Theorem 3.3 at small scales.** Uniform comparison estimates suffice for the local threshold argument. The exact leading constant and the uniform relative-error estimate are also proved [separately](../Fujii/FractionalSmallScaleAsymptotic.lean).
* **The corollary on complete monotonicity.** For $r=q+1$ with $q>0$, the paper invokes Bernstein's theorem and uniqueness. [FractionalLaplaceInversion](../Fujii/FractionalLaplaceInversion.lean) uses signed derivatives at $1+(j+1)/c$ to test Gamma averages of the tilted density. Concentration at each $c>0$ gives its pointwise nonnegativity.

## Limits of the conclusions

The unconditional counterexample at exponent 45 refutes a proposed limit. Its proof assumes that limit for a contradiction, derives `RH4` from it, and uses the strict upper bound on the critical exponent. The two-sided oscillation assertion in Theorem 2.2 still assumes `RH4`.

The narrow enclosure of the critical exponent and the local tangency calculation are reported in v1 with details omitted. The [index](PAPER-COVERAGE.md) records their Lean counterparts and the hypotheses on each. Local uniqueness in the tangency box and a one-sided inequality leave the global threshold identification open. All three Section 4 conjectures are stated as propositions.
