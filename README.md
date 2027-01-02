# Fisher Monotonicity Without a Computer and Instant Smoothing for 3D Boltzmann Gases

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2027-01-02)  
**Permanent record:** https://mathpreprints.org/JXZWH.NQBKV  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25888220  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25855912

## Abstract

We advance the Fisher-information theory of Imbert, Silvestre, and Villani for the three-dimensional spatially homogeneous Boltzmann and Landau equations in three directions, completely analytically and with constructive constants. First, for every physical repulsive inverse-power-law potential V(r) ∝ r^(−(q−1)) (q > 2, γ_q = (q−5)/(q−1), s = 1/(q−1)), we prove an explicit two-sided comparison c₁(p) b_(pow,s) ≤ b_(col,q) ≤ C₂(p) b_(pow,s) (p = q−1, under the standard turning-point time-scale normalization) against the heat-subordinated kernel b_(pow,s)(cos θ) = (sin(θ/2))^(−2−2s), certifying Λ_(b_(col,q)) ≥ (25/24)·γ_q²/4 > γ_q²/4 uniformly on q ∈ (2,7/3] and eliminating the three-dimensional numerical verifications of Imbert–Silvestre–Villani and Tabary (including Tabary's unsymmetrized cutoff bridge). Second, Riccati heat subordination on the unit sphere S² yields the superlinear spherical Fisher dissipation bound K_(b_(pow,s))(f) ≥ c_s^(sup) M^(−θ) I_(S²)(f)^(1+θ) for every smooth strictly positive even density f on S² with mass M and every θ ∈ (0,s], with a θ-independent explicit constant (exponent sharp at θ = s; impossible for bounded cutoff kernels). Third, an exact orthogonal covariance decomposition gives the zero-additive-constant coercivity estimate D_(L,0)(f) ≥ (3 − λ_max(Θ_f)) I(f | M) ≥ (2/√3) e^(−H(f|M)) I(f | M) and a unified integrated superlinear Fisher dissipation inequality for smooth Schwartz solutions of non-cutoff Boltzmann (0 < s < 1, −3 < γ ≤ 1) and Landau (s = 1, −3 ≤ γ ≤ 1) whose constants, for fixed collision parameters, depend on the initial data only through relative entropy H₀ and moment bounds (with no Hᵏ or Lᵐ inputs). Combined with self-contained H₀-only moment bounds, this yields I(f₀)-independent creation-to-decay (O(1/log(1+t)) for Coulomb Landau from five moments; O(t^(−1/s)) creation and O(t^(−(1−s)/s)) decay for soft Boltzmann), global weak (H-)solutions from rough L¹_(q₀) ∩ L log L initial data carrying these quantitative Fisher and L³ bounds without weighted-L^∞ assumptions (Boltzmann γ ∈ (−3,0], including γ+2s ≤ −2; Landau γ ∈ [−3,0]), and explicit polynomial (from a single finite moment) and stretched-exponential (under a stretched-exponential moment envelope) relaxation of I(f_t | M), ‖√(f_t) − √M‖_(H¹(ℝ³)), and ‖f_t − M‖_(L³(ℝ³)).

## Lean 4 Verification

Lean 4 and nanoda checked the proofs. The `lake comparator` check matched 16 selected statements. Five are direct and eleven follow given cited theorems from the literature. The [Lean guide](lean/README.md) gives the precise hypotheses, including the finite initial exponential moment required for the automatic Landau estimate. The cited results on heat flow, classical solutions and moment bounds are inputs. They are not proved here.

Theorem numbers as in version 3 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boltzmann_landau_fisher_relaxation/

## Contents

- `paper/boltzmann_landau_fisher_relaxation_v3.pdf`: the paper (v3, 44 pages).
- `paper/boltzmann_landau_fisher_relaxation_v3.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 02:30:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982560** (`2027-01-01 02:34:15 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 03:35:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982566** (`2027-01-01 03:46:12 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-02 04:00:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982712** (`2027-01-02 04:12:13 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_landau_fisher_relaxation/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (401 files: lean/, comparator/) | RFC 3161 (DigiCert): `2027-01-01 23:53:01 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982684** (`2027-01-02 00:11:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
