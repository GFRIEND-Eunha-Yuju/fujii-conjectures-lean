# On the Fujii conjectures in Lean 4

This repository formalizes the prime races in Ziyu Neroli's [*On the Fujii conjectures*, v1](https://arxiv.org/abs/2611.32862v1). For odd primes the character is positive on the class 1 modulo 4 and negative on the class 3. A negative sum therefore means that the class 3 leads.

**The six numbered results in Sections 2 and 3 assume `Fujii.RH4`.** This says that every zero of the nonprincipal Dirichlet L-function modulo four in the open critical strip has real part one half. [Basic.lean](Fujii/Basic.lean) defines the character and the hypothesis. The project leaves `RH4` open.

* For exponential weights with $a>0$, `Fujii.theorem_two_two` gives strict negativity at every positive scale and divergence to negative infinity through the critical exponent, including the endpoint. Above it the limsup and liminf are opposite infinities.
* At exponent 45, `Fujii.original_first_limit_fails_at_45` rules out the conjectured limit **unconditionally**. Two-sided unbounded oscillation at 45 still uses `RH4`.
* For integer orders $k\ge 1$, `Fujii.theorem_two_three` proves strict negativity and divergence to negative infinity. The function $x\mapsto -S_{1,k}(1/x)$ is completely monotone exactly when $k\ge 2$. The family of all positive integer-order limits is equivalent to `RH4`.
* For $a,r>0$, `Fujii.theorem_three_three` separates the two thresholds at sharpness 1 and proves local coincidence around the critical exponent. The corollary characterizes complete monotonicity of $z\mapsto -S_{a,r}(z^{-1/a})$ by $r\ge 1+g(a)$, including equality.

Start with [Fujii.lean](Fujii.lean) for the public import and [the paper-to-code index](docs/PAPER-COVERAGE.md) for the statements, historical equivalences, saddle asymptotic and numerical bounds. This formalization states the three conjectures in Section 4 and leaves them open. The index lists the local results established for them.

## Reproduce the checks

Use Lean `leanprover/lean4:v4.36.0`, Git and Python 3. The [Lake manifest](lake-manifest.json) pins Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and records its dependencies. Run the commands at the repository root in a fresh checkout. The Mathlib cache step is optional.

```sh
python3 scripts/verify.py --data-only
lake exe cache get
LEAN_NUM_THREADS=4 lake build
python3 scripts/verify.py
```

**Plan for a large server build.** The 18 input files occupy about 109 MiB. The private proof objects for the ordinary zeta certificates alone occupy about 1.4 TiB in a full build. Allow additional disk space, memory and many memory mappings for the combined import and the replay. The example limits Lake concurrency to four workers. Tune this to the available memory. The [verification guide](docs/REPORT.md) describes the checks and smaller targets.

[Replay.lean](scripts/Replay.lean) contains 36 explicit `example` checks, two `#check` commands and 43 `#print axioms` commands. The verifier expects exactly `propext`, `Classical.choice` and `Quot.sound` for each. Mathematical hypotheses remain visible in theorem types.

## Errata and deviations

The [scope notes](docs/ERRATA-AND-DEVIATIONS.md) describe how the proofs differ from v1 and explain the limits of the numerical results. No correction to a numbered theorem is proposed.

## Credits and license

See [CREDITS.md](docs/CREDITS.md) for the paper, upstream projects and licenses. The project-authored material is distributed under [Apache-2.0](LICENSE). Bundled components retain their own terms and notices.
