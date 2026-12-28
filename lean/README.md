<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Two Lean declarations prove Theorem 1.1, Corollary 1.2 and Theorem 1.3 using only Lean's three standard axioms. No external result is assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs have the stated types. | Passed |
| nanoda | An independent kernel checked the proofs exported by Comparator. | Passed |
| Comparator | The theorems proved match the separately stated Lean theorems. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weak-exchange-phase-separation-t-j-model/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Light Doping Splits the 3D t-J Model into Hole-Free and Hole-Rich Phases at Every Fixed Weak Exchange

[Version 2](https://doi.org/10.5281/zenodo.25705469) is by Dave Goel. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model).

## Results

The hopping amplitude is one. The t-J Hamiltonian acts on an even cubic torus of side L with at most one electron per site. The excess energy for h holes is the ground energy minus the undoped ground energy plus 6h. Write e_J(δ) for its thermodynamic limit per site at hole density δ.

**Theorem 1.1.** For every 0 < ν < 1 there is a positive threshold Jν. For every fixed 0 < J ≤ Jν the limit exists along every sequence of even sides L ≥ 4 tending to infinity with integer 0 ≤ h ≤ L³ and h/L³ tending to δ in [0,1]. The right derivative μ_J of e_J at zero exists, and e_J(δ) = μ_J δ throughout 0 ≤ δ ≤ (1−ν)ρ_* J^(3/5).

**Corollary 1.2.** For all sufficiently small J > 0 the interval of linearity from zero has a largest endpoint δ_J. As J decreases to zero, μ_J J^(−2/5) tends to κ₃ and δ_J J^(−3/5) tends to ρ_*. The [guide](WHAT_TO_READ.md) gives the constants.

**Theorem 1.3.** Fix ν and J in the range of Theorem 1.1. For every ε > 0 and every real B, some positive integer cube side q = ℓ J^(−1/5) with ℓ > 0 and ℓ > B works on all sufficiently large even tori. Take any ground state, pure or mixed, with h/L³ ≤ (1−ν)ρ_* J^(3/5), and any nonempty set of cube origins. A common translation, which can depend on the state and origins, makes the expected fraction of cubes containing between ερ_*ℓ³ and (1−ν)ρ_*ℓ³ holes at most ε. Both endpoints count. Cubes may overlap. This includes the divisions in the paper. For the prescribed minimum in version 2, take B equal to that minimum. The cubes can therefore be arbitrarily large at each fixed J.

[RegistryChallenge.lean](RegistryChallenge.lean) groups the two theorems to preserve their common threshold. The comparison files refer to the numbering in version 1. Version 2 keeps those numbers and makes the lower bound on cube size explicit in Theorem 1.3. Its two open proof bodies are the questions for Comparator. [RegistrySolution.lean](RegistrySolution.lean) supplies both proofs. The solution and its dependencies contain no open proof bodies. The [claim map](CLAIM_MAP.tsv) covers the three Section 1 results. Auxiliary results are used within the library and are outside the separate comparison.

## How to verify

Install Git, Python 3 and the Lean toolchain manager elan. Allow ample memory for parallel builds. A build with 24 threads used over 18 GiB in total. On a smaller machine, set `LEAN_NUM_THREADS=4` in the environment to reduce parallelism. In this folder run

```bash
./scripts/check.sh
```

The script checks the statement manifest, scans the sources, builds the solution with the pinned dependencies, prints the axioms and checks the declarations in the claim map. The final line on success is `PASS Build, source scan and mapped declaration audit.`

To compare the statements and their proofs, run

```bash
lake comparator
```

See the [reading guide](WHAT_TO_READ.md) for the model, the comparison scope and the proof route.

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean work and documentation. The Hubbard modules from revision 595efa3b and the earlier portions listed in NOTICE retain their Apache-2.0 terms. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE).
