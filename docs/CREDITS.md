# Credits and source provenance

The mathematical reference is Ziyu Neroli, [*On the Fujii conjectures*, arXiv:2611.32862v1](https://arxiv.org/abs/2611.32862v1). Cite the paper for its mathematical results and the repository revision for the Lean implementation. The historical questions and equivalences are due to Fujii and the authors cited in the paper.

## Software and formal proofs

The development uses Lean 4 and [Mathlib](https://github.com/leanprover-community/mathlib4) at the revisions in [lean-toolchain](../lean-toolchain) and [lake-manifest.json](../lake-manifest.json). The [Mathlib license](../licenses/mathlib/LICENSE) is included. The source tree also contains selected upstream modules, compatibility changes, and proof and certificate infrastructure from the following projects.

| Component | Upstream revision | Included notices |
| --- | --- | --- |
| Explicit estimates and finite-height bounds | [Garald1/RSBounds](https://github.com/Garald1/RSBounds/tree/82d7a55f02e52cd071cd8ed800cc889a23ad3e61) | [License and nested notices](../licenses/RSBounds/THIRD_PARTY_NOTICES.md) |
| Ordinary zeta certificates and zero interval inputs | [smmercuri/zeta](https://github.com/smmercuri/zeta/tree/8c33343004adc68a97f7b46a152c035323163eaa) | [License](../licenses/Zeta18956/LICENSE) |
| Analytic number theory | [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/16a8986210e61636b13d58cec400e8c467441b70) | [License](../licenses/PNTZeta18956/LICENSE) |
| Ternary Goldbach infrastructure | [calr3/ternary-goldbach](https://github.com/calr3/ternary-goldbach/tree/393d56d4bc4502a2e613e06cf8e13cc28d2a819c) | [License and notice](../licenses/Ternary/) |
| Blueprint support | [hanwenzhu/LeanArchitect](https://github.com/hanwenzhu/LeanArchitect/tree/9f3bb53916b9d6fa05b7777389e1844f82b1c9a6) | [License](../licenses/LeanArchitect/LICENSE) |
| Analytic estimates in the GoldbachLean import tree | [sthubbar/goldbach-lean](https://github.com/sthubbar/goldbach-lean/tree/c213f6f704d158d9d5dffed820cc0a3f1a15aa0b) | [Attribution and port notes](../Vendor/GoldbachLean/ATTRIBUTION.md) |

The [sx349 project](https://github.com/sx349/goldbach-small-cofactor-asymptotic-lean) supplied the `Target2` material and its accompanying upstream port. See [its notice](../licenses/sx349/NOTICE). The earlier GoldbachLean attribution describes a 117-file port. The `Fujii` import closure retains 112 Lean modules under `Vendor` and the original attribution record. Statements about the full upstream port in that record refer to the upstream snapshot. Further license texts are retained for [goldbach-proofs](../licenses/goldbach-proofs/LICENSE) and [Nicholas Bulka](../licenses/nicholas-bulka/LICENSE).

Two additional ports have their own source revisions.

* [PrimeBounds](../TenProgress/PrimeBounds.lean) adapts the elementary Chebyshev estimates through `psi_lower` from [PrimeNumberTheoremAnd at `471f10c`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9). The file documents the changes to the estimates and the interval checks.
* [HadamardBasic](../Fujii/BetaZeroMassHadamardBasic.lean) and related modules for the beta zero sum use [goldbach-proofs at `d55dbbb`](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d55dbbb417bb4e5f3a36f8401180c1a0057e90f9). The source headers credit JiangZhexin's `linnik-69-slab` reference proof and Nicholas Bulka's Hadamard library.

The [ternary-goldbach notice](../licenses/Ternary/NOTICE) describes its own upstream distribution. This repository separately includes the RSBounds modules listed above.

## Licensing

The [root license](../LICENSE) is Apache-2.0 for the project-authored material. Upstream notices and licenses govern the corresponding components. In particular, retain the MIT texts and nested licenses collected under [licenses/RSBounds](../licenses/RSBounds/) when redistributing those sources. Paths mentioned inside preserved third-party notices may refer to the upstream repository layout.
