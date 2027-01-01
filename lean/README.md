<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs. Comparator matched the 20 selected Lean statements.**

The proofs use the named mathematical hypotheses listed below. No custom Lean axioms are declared.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proof library builds and the axiom audit covers all 77 mapped declarations. | Passed |
| nanoda | An independent checker verified the exported proofs for the 20 selected declarations and their dependencies. | Passed |
| Comparator | The proved theorems match the 20 stated Lean declarations in RegistryChallenge.lean. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boltzmann_landau_fisher_relaxation/
<!-- LIVE-LINKS-END -->

# Fisher Monotonicity Without a Computer and Instant Smoothing for 3D Boltzmann Gases

Dave Goel

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation). [Version 2 on Zenodo](https://doi.org/10.5281/zenodo.25857000) fixes the manuscript for this formalization.

Classical spherical heat evolution, the Landau and Boltzmann Cauchy theories and global Landau moment estimates appear as explicit theorem hypotheses where indicated. These external results are not proved here. Their precise scope and sources are listed below.

## What the proof covers

All velocity densities called normalized here are nonnegative almost everywhere and have mass one, mean zero and second moment three. The reference Maxwellian M is the standard Gaussian. Entropy is the integral of f log(f/M) with natural logarithm. The creation and decay bounds concern relative Fisher information. For normalized densities with a square-integrable weak gradient of the square root it equals the usual Fisher information minus three, and is zero at M.

In the weak existence results, the initial density has finite integral of f log(1 + f), entropy at most H and a finite moment of order max(2,(2−γ)/s), with s = 1 for Landau. For the integrated information inequalities of Theorem 5.2 assume classical positive normalized solutions with uniform Schwartz bounds on compact positive time strips, joint continuity of all velocity derivatives of the density and its time derivative, and entropy at most H. For creation and polynomial relaxation on smooth solutions, also assume normalization at time zero, joint measurability of the flow on the whole time line, the entropy law and initial continuity of the moments used. In the Boltzmann case the entropy production integrand is integrable at almost every positive time. The collision parameters are fixed throughout each estimate.

The library treats seven theorems, one corollary, two propositions and four lemmas. The comparison checks a selection, with the differences listed in the guide. The [claim map](CLAIM_MAP.tsv) lists selected declarations for each printed result. Of 77 mapped declarations, 49 use no outside mathematical input beyond the development and Mathlib, and 28 invoke named hypotheses from the literature. The 20 comparison targets include 8 of the first kind and 12 of the second. They include the exponent obstructions, physical kernel hypotheses and the time-slice Sobolev estimates. The quantitative Chebyshev examples, complementary physical margin estimate and general stretched-exponential estimates are also in the library. The [guide](WHAT_TO_READ.md) describes the definitions, arguments and input statements.

| Printed result | Conclusion and scope |
| --- | --- |
| Theorem 3.4 | Exact sine-power eigenvalues, the integral representations and heat-kernel cutoffs. For 0 < s < 1 the kernel identity holds on [−1,1), with divergence at the forward pole. All of part (d), including its cutoff estimates, uses the heat input and the proved local bound 5. |
| Theorem 3.5 | Explicit comparison for inverse-power collisions. The margin and both cutoff statements use the heat input. For 1 < p ≤ 4/3 the unsymmetrized cutoff inequality includes integrable nonnegative even sphere densities with zeros. |
| Theorem 4.1 | Superlinear angular dissipation for smooth positive even data at 0 < θ ≤ s < 1, given classical heat evolution. Transfer assumes a positive lower comparison. For the truncated estimate take 0 < δ ≤ 1/2 and spherical Fisher information at most 4 times the mass divided by δ. |
| Theorem 4.4 | For classical positive unit-mass solutions with the specified strip decay, the integrated lift assumes −3 ≤ γ ≤ 1, a positive finite second angular moment and a certificate L ≥ γ²/4, including equality. The power estimate requires a strict margin, a lower kernel comparison and classical heat evolution. |
| Theorem 5.2 | For 0 < θ ≤ s, the integrated estimates cover −3 < γ ≤ 1 for Boltzmann and −3 ≤ γ ≤ 1 for Landau with s = 1. The Boltzmann estimate also assumes a positive finite second angular moment, a positive lower power comparison, a strict certificate and the heat input. |
| Theorem 6.2 | Instantaneous relative Fisher information bounds and global weak solutions. Weak existence assumes classical Cauchy theory. It covers −3 ≤ γ ≤ 0 for Landau and −3 < γ ≤ 0 for Boltzmann with two-sided angular power comparison and a strict margin. Both Boltzmann branches use the kernel and parameter hypotheses of Theorem 5.2 (`BoltzmannRange`) and heat evolution. The smooth ranges are those of Theorem 5.2. |
| Theorem 6.4 | Relative Fisher information decays polynomially with an admissible moment above the soft threshold, and faster than every inverse power with all moments. For stretched-exponential decay assume the exponential envelope in the paper, uniform over approximants in the weak case. The automatic soft Landau case uses cited global moment estimates. The Boltzmann decay statements use heat evolution. |
| Corollary 6.5 | Three estimates on a single time slice for normalized densities whose square roots have square-integrable weak gradients, given the two upper bounds Φ and C₁ on relative Fisher information. |

For a constructed path with γ ≤ 0, the polynomial bound at t ≥ 1 applies simultaneously to every q ≥ max(2,(2−γ)/s) with finite initial moment. At the soft Landau threshold q = 2−γ the polynomial exponent is zero. Theorem 6.2 gives the separate bound proportional to 1/log(1+t) there. For Coulomb collisions this uses a fifth moment. In the automatic Landau estimate assume a finite initial exponential moment with a > 0 and β > 0. For −2 ≤ γ < 0 the order β must be below 2, and for −3 ≤ γ < −2 it must be below (γ+4)/abs(γ+1). The polynomial constants may depend on the moment order. In [Joint](Fisher/Joint.lean) the proof chooses the constants for the entire family of orders before the initial density and uses a single path for every applicable bound. At positive times the common approximating envelope uses the weight exp((a/2)⟨v⟩^β), with the same order β. The proof bounds the initial moment separately. The stretched bound applies for t ≥ 1.

Here p is the physical potential exponent minus one. For the sine-power kernel, the exponent in the superlinear spherical bound is sharp. The proof does not assert optimality of its numerical coefficient.

The theorems give the creation and decay rates and assert the existence of uniform positive prefactors. The guide identifies formulas used in the proofs. The envelope factor in the automatic exponential estimate can depend on the initial density.

The gain in regularity occurs even for data with no finite initial Fisher information. For example, [RoughExample.lean](Fisher/RoughExample.lean) doubles the Gaussian on two opposite quadrants and sets it to zero elsewhere. This density has all the Gaussian radial moments but no square-integrable weak gradient of its square root. [CreationExample.lean](Fisher/CreationExample.lean) applies the construction at the Coulomb endpoint and for physical Boltzmann kernels in the weak-existence range.

## Mathematical inputs

* For smooth positive even data, `HeatExistence` supplies smooth positive even evolution by the heat-kernel series, with mass conservation, the weak heat equation, and continuity and positive-time differentiability of spherical Fisher information. It is the sole field of `SphereAnalysis`. The spherical jump bound is proved by averaging over great circles.
* For −3 ≤ γ ≤ 0, `LandauTheory` supplies classical existence for every smooth normalized density bounded above and below by positive multiples of the standard Gaussian. It also assumes positive-time regularity for every solution in `GaussianLandau`, and the classical entropy inequality for each such regular solution with continuous initial entropy. See [Guillen and Silvestre](https://arxiv.org/abs/2311.09420) and the precise scope in the guide.
* `BoltzmannTheory` gives local regularity and a continuation alternative for −3 < γ < 0, 0 < s < 1 and γ + 2s > −2. The angular kernel must satisfy `AngularKernel` and `KernelVersions`. The input applies to prepared smooth normalized data with an exact Gaussian tail, a Gaussian lower bound and polynomial supremum bounds of every order. It also supplies almost-everywhere initial convergence, spatial continuity, positivity and polynomial bounds of every order near time zero. See [Henderson, Snelson and Tarfulea on local solutions](https://arxiv.org/abs/2207.03497) and [their continuation result](https://arxiv.org/abs/2311.02235). The proof checks the continuation bounds and the entropy law.
* `CDHWeak` and its smooth specialization `CDHBounds` express the global estimates of [Carrapatoso, Desvillettes and He](https://arxiv.org/abs/1510.08704). Passing from the global weak estimate to the smooth version uses `LandauTheory` to extend a solution at its terminal time. The finite-interval application uses the initial trace of the smooth solution.

These results are explicit hypotheses. The axiom audit lists the kernel axioms used by each proof. The hypotheses remain in the theorem statements.

## How to verify

Install Lean through [elan](https://github.com/leanprover/elan), plus Git, Python 3 and Bash. The toolchain file pins Lean 4.37.1 and the manifest pins Mathlib. From this directory run

```sh
./scripts/check.sh
```

The command checks the statement hashes, builds the proofs, and verifies the axiom reports for the mapped declarations. Its final line is `Build and axiom audit passed.` See the [comparison instructions](comparator/README.md) for the separate statement check.

## Rights

Copyright (C) Dave Goel 2026–now. This snapshot is licensed under [CC-BY-NC-SA-4.0](../LICENSE).
