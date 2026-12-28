# Reading the proofs

Light Doping Splits the 3D t-J Model into Hole-Free and Hole-Rich Phases at Every Fixed Weak Exchange

Dave Goel · [Version 2](https://doi.org/10.5281/zenodo.25705469)

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The two declarations

Read [RegistryChallenge.lean](RegistryChallenge.lean) together with [WeakExchange/Model.lean](WeakExchange/Model.lean). [LargeCubes.lean](WeakExchange/LargeCubes.lean) gives the spatial statement with a prescribed lower bound on the scaled side. The solution uses [large_cubes](WeakExchange/LargeCubeProof.lean) for the joint result and the third component of [three_dimensional](WeakExchange/FlexConclusion.lean) for the corollary. The model definitions allow a dimension parameter. Both comparisons specialize it to three.

* `WeakExchange.theorems_1_1_and_1_3` proves `LargeJointLaw .d3`. For each deficit 0 < ν < 1 one positive exchange threshold works for both assertions. It includes convergence of the excess energy per site along every sequence of even tori with L ≥ 4 tending to infinity, integer 0 ≤ h ≤ L³ and h/L³ converging in [0,1]. The comparison states this convergence for the small positive exchanges of Theorem 1.1. The separate library theorem `thermodynamic` in [Thermo.lean](WeakExchange/Thermo.lean) treats every positive J.
* `WeakExchange.corollary_1_2` proves `LimitingLaw .d3`. It includes attainment of the largest endpoint for all sufficiently small positive exchanges, and both limits from above at zero. The derivative in the first result is a right derivative at zero. Its existence is part of `AffineAt`. In reading the corollary, the existence of the thermodynamic limit and the derivative for small positive J comes from the joint result, for example with ν = 1/2.

## Normalization and spatial statement

[HubbardFerro/Model.lean](HubbardFerro/Model.lean) defines the Fock space, projected Hamiltonian, ground energy and ground states in the namespaces `HubbardCoexistence` and `HubbardFerro`. Set U = 4/J so that the coefficient 4/U is J. The hopping amplitude is one. For h holes on N = L³ sites the excess energy per site is (F_h − F_0 + 6h)/N. With a the undoped singlet density and K₃ = (3/5)(6π²)^(2/3), the constants are ρ_* = (3a/(2K₃))^(3/5) and κ₃ = (5/3)K₃ ρ_*^(2/3). The definition of a uses a limit superior. The earlier [exchange density proof](HubbardCoexistence/Phys/ExchangeDensity.lean) establishes convergence.

The ground energy per site in the abstract and the excess energy in Theorem 1.1 differ by an affine function. The finite identity `normalized_energy` in [Mixture.lean](WeakExchange/Mixture.lean) and the bound `raw_zero_bound` in [Bulk.lean](WeakExchange/Bulk.lean) give the original energy per site in the limit as e_J(δ) − aJ − 6δ. Its slope on the interval is μ_J − 6. The largest endpoint is unchanged.

For example, choose ν = 1/2 and 0 < J ≤ Jν. The limiting energy is linear at density ρ_* J^(3/5)/4. At that density, rounding the number of holes down stays below the cutoff. For ε = 1/10 choose a real lower bound B large enough that the interval from ρ_*ℓ³/10 to ρ_*ℓ³/2 has length at least one whenever ℓ > B. The spatial assertion gives a positive integer side q with ℓ > B on all sufficiently large even tori. Take disjoint q-cubes on a torus of side a large even multiple of q. For each ground state some common translation makes the expected fraction with counts in [ρ_*ℓ³/10, ρ_*ℓ³/2] at most 1/10, where ℓ = q J^(1/5). The statement also works for overlapping families. The translation can depend on both the ground state and the chosen origins. It gives no connectedness conclusion. Applying the corollary along J = 1/n for positive integers n tending to infinity gives the two limits on this sequence.

## Proof route

1. [FlexTexture](WeakExchange/FlexTexture.lean) proves a weighted one-hole bound. The constants are chosen before the rectangular mesh. [FlexJitter](WeakExchange/FlexJitter.lean) realizes the independent endpoint displacements and circle translations of Section 8 as meshes. The canonical interval in each coordinate runs between successive perturbed endpoints.
2. [FlexLaw](WeakExchange/FlexLaw.lean) uses the full smooth exchange measurement. In the exterior reduction the low-exchange region is intersected with the region of the nonvoid cubes and their neighbors. This leaves the measured wave unchanged. [FlexReduction](WeakExchange/FlexReduction.lean) combines the exchange, kinetic and truncation estimates for that law.
3. [FlexMatchBeta](WeakExchange/FlexMatchBeta.lean) identifies the bad charge after averaging over the actual partition draws. [FlexBeta](WeakExchange/FlexBeta.lean) proves the required containment on the surface. [FlexSupply](WeakExchange/FlexSupply.lean) combines the finite samples for the different partition shapes into one law for all radii.
4. [FlexReference](WeakExchange/FlexReference.lean) controls the translated reference state by the whole-torus bound and translation covariance. [FlexConclusion](WeakExchange/FlexConclusion.lean) assembles the common measurements, the trial state and the surface estimates. [FlexResult](WeakExchange/FlexResult.lean) uses the contour and replacement arguments to give the three conclusions. Auxiliary conditional statements in the library are used only with proofs of their premises on this route.

5. [LargeCubeProof](WeakExchange/LargeCubeProof.lean) keeps the freedom to choose a sufficiently high block level. For fixed J, ν and ε, the error tends to zero while the scaled side tends to infinity. Both inequalities therefore hold at a common level. Version 2 of Theorem 1.3 allows any prescribed minimum for ℓ after ε is chosen. In Lean, setting B to that minimum gives ℓ strictly larger and a positive integer side ℓR. The result gives a suitable size for each minimum. The comments comparing this result to the printed statement refer to version 1.

## Sources and checks

The six Hubbard libraries are the required modules of the [earlier Lean formalization](https://github.com/david44hello/paper_energy-of-doped-holes-hubbard-model/tree/595efa3be2f2eab785302694a5e09c3618904da0/lean). In the unchanged Hubbard modules, references to `RegistryChallenge.lean` and to theorem numbers belong to their original papers. The comparison for this paper concerns the two declarations above in `WeakExchange`.

The proofs use Lean 4.35.0 and Mathlib at v4.35.0. See [NOTICE](../NOTICE) for rights and adaptations.

The proof import is separate from the challenge. The compared statements share the definitions in WeakExchange.LargeCubes and its imports. Comparator compares the two Lean types using that common definition layer. Checking the correspondence of those definitions with the paper requires reading them. [PrintAxioms.lean](PrintAxioms.lean) prints the two targets and the joint result. The allowed axioms are propositional extensionality, classical choice and soundness of the quotient construction. No numerical test or external theorem is an additional input.
