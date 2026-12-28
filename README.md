# Light Doping Splits the 3D t-J Model into Hole-Free and Hole-Rich Phases at Every Fixed Weak Exchange

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/TNHXL.LSBCJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25705469  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25595349

## Abstract

We consider the t-J model on the simple cubic lattice in the thermodynamic limit, for a fixed small ratio J/t. Emery, Kivelson and Lin argued in 1990 that a lightly doped antiferromagnet separates into a phase without holes and a phase that is rich in holes. We prove this for the t-J model in three dimensions: there is J₀ > 0 such that for every fixed 0 < J/t ≤ J₀ the energy per site of the ground states is exactly an affine function of the density of holes on an interval [0, δ_J] with δ_J > 0. As J/t → 0, the number δ_J (J/t)^(-3/5) converges to a constant ρ_*, which is given explicitly in terms of the ground state energy of the undoped antiferromagnet. The two phases are seen in space: for every ν > 0 and small fixed J/t, if the density of holes is at most (1-ν) ρ_* (J/t)^(3/5), then a suitable cube size, which can be chosen as large as we like, and a suitable translation make the expected fraction of cubes with an intermediate density of holes arbitrarily small. So nearly every cube has either almost no holes, or at least the density (1-ν) ρ_* (J/t)^(3/5). The proof is a contour argument for strongly correlated states at a fixed value of J/t. The contours are defined by the numbers of holes in blocks on infinitely many scales. An essential step joins quantum states along a surface, with explicit local error bounds that are small compared with the contour gain in the application.

## Contents

- `paper/weak_exchange_t_j_model_v2.pdf`: the paper (v2, 38 pages).
- `paper/weak_exchange_t_j_model_v2.tex`: its LaTeX source.
- [`lean/`](lean/README.md): Lean 4 proof of the Section 1 results (Theorem 1.1, Corollary 1.2, and Theorem 1.3).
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
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 06:24:05 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981956** (`2026-12-28 06:27:04 UTC`)
- **`v2-lean`** — [`timestamps/v2-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_weak-exchange-phase-separation-t-j-model/blob/main/timestamps/v2-lean/SHA256SUMS.txt) (1,535 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-28 16:26:49 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted `2026-12-28 16:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
