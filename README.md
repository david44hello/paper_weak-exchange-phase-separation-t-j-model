# Light Doping Splits the 3D t-J Model into Hole-Free and Hole-Rich Phases at Every Fixed Weak Exchange

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/TNHXL.LSBCJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25790360  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25595349  
**Hexagon Math:** https://hexagonmath.org/2612.10750

## Abstract

When a few electrons are taken out of an antiferromagnetic insulator, they leave holes. Emery, Kivelson and Lin argued in 1990 for the t-J model that these holes gather: the system separates into a phase without holes and a phase that is rich in holes. For weak exchange J this was proved only in the limit in which J and the density of holes go to zero together, or up to a small relative error in the energy. We prove it on the simple cubic lattice at every fixed weak exchange. Let t be the hopping amplitude. There is J₀ > 0 such that for every fixed 0 < J/t ≤ J₀ the ground state energy per site in the thermodynamic limit, as a function of the density of holes, is exactly a straight line from zero up to a density δ_J > 0. The largest such δ_J is asymptotic to ρ_* (J/t)^(3/5) as J/t → 0, with a constant ρ_* that is explicit in terms of the ground state energy of the undoped antiferromagnet. The separation is also visible in space: if J/t is small enough and the density of holes is below δ_J and not too close to it, then in the ground states nearly every cube of a suitable division into large cubes has either almost no holes, or nearly the density δ_J or more. The proof combines contours on infinitely many scales with a method for joining quantum states along a surface.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/tree/main/lean (checked with lake comparator and nanoda). The main results, Theorem 1.1, Corollary 1.2 and Theorem 1.3, are proved in Lean. No result of others is assumed, and no step of this paper is assumed. The separate comparison of statements covers these three results. The auxiliary results of the paper are used within the library and are not compared one by one. Not formalized: the conjectures and open questions of Section 16, which are not proved in the paper either, and the figures. Theorem numbers as in version 3 of the paper; those of versions 1 and 2 are the same.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_weak-exchange-phase-separation-t-j-model/

## Contents

- `paper/weak_exchange_t_j_model_v3.pdf`: the paper (v3, 48 pages).
- `paper/weak_exchange_t_j_model_v3.tex`: its LaTeX source.
- `paper/fig1_phase_diagram.pdf, paper/fig2_energy_and_cubes.pdf, paper/fig3_blocks.pdf, paper/fig4_joining.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `THIRD_PARTY/`: required license texts for earlier or third-party material.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE` and `THIRD_PARTY/Apache-2.0.txt`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 09:45:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981424** (`2026-12-24 10:06:40 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (1,535 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-28 16:26:49 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-28 16:26 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 06:24:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981956** (`2026-12-28 06:27:04 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:37:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982308** (`2026-12-30 12:43:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
