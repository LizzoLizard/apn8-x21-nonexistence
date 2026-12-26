# Nonexistence of 8-Bit APN Permutations of the Form $x^{21} + Q_2(x) + L(x)$ over $\mathbb{F}_{2^8}$

[![CI](https://github.com/LizzoLizard/apn8-x21-nonexistence/actions/workflows/lean.yml/badge.svg)](https://github.com/LizzoLizard/apn8-x21-nonexistence/actions/workflows/lean.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25643410.svg)](https://doi.org/10.5281/zenodo.25643410)

**Author:** Daniel Ayomide Shittu (Rowan University) · **Date:** December 25, 2026 · **DOI:** https://doi.org/10.5281/zenodo.25643410 · **Repository:** https://github.com/LizzoLizard/apn8-x21-nonexistence

This repository contains the complete standalone zero-Mathlib Lean 4.15.0 formalization (`formalization.yaml` + `leanprover/comparator` Challenge/Solution suite unifying all 46 Pure-`Init` modules), cryptographic checksum manifest (`SHA256SUMS.txt`), and 23-page manuscript (`paper/manuscript.tex`, `paper/paper.pdf`) proving unconditionally:

> **Main Theorem.** *No permutation of the form $P(x) = x^{21} + Q_2(x) + L(x)$ over $\mathbb{F}_{2^8}$ (where $Q_2$ is homogeneous quadratic and $L$ is $\mathbb{F}_2$-linear, spanning all $2^{288}$ maps) is almost perfect nonlinear (APN).*

The proof requires **zero symmetry assumptions**, **zero nonlinearity assumptions**, and **zero heuristic sampling**. Unlike hybrid computer-assisted proofs relying on external C or GPU search programs, **every reduction from $Q_S$-erasure onward AND the exhaustive exclusion of all $786{,}432$ remaining leaves across $12$ affine slices are formally verified directly inside the Lean 4.15.0 kernel** across **46 standalone zero-Mathlib Pure-`Init` files** (`121,823` lines, `9,694` theorems and lemmas; zero `sorry`, zero `native_decide`, zero `set_option`, zero custom axioms), unified into a single 100% unconditional Grand Master Closure Theorem (`APN8X21Challenge.no_8bit_x21_60d_core_apn_bijection`) in `lean/Solution.lean`.

## Proof Overview

1. **Rank-68 Bijection Reduction ($2^{288} \to 60\mathrm{D}\ Q_H \times 96\mathrm{D}\ Q_S \times 64\mathrm{D}\ L$):** Bijectivity forces the odd-parity quadratic component into a $60$-dimensional $\mathbb{F}_4$-Hermitian null-polarity subspace $Q_H$ parametrized by $(a_0,\dots,a_7) \in \mathbb{F}_{2^8}^7 \times \mathbb{F}_{16}$.
2. **$Q_S$-Erasure Reduction ($2^{288} \to 2^{60}$):** Second-order derivatives along $\mathbb{F}_4$-lines satisfy $D_{\omega d}D_d(Q_S+L)\equiv 0$ and $D_{\omega d}D_d P = P_H(d)$. Combined with the $M_b$ orientation trichotomy and $x_b\neq +2$ exclusion, all $160$ bits of $(Q_S, L)$ are unconditionally erased, leaving $\mathrm{score}(P_H) = N_{12} + n_{-2} + z_0 \ge 170$ and $170 + N_{64} \le N_{192} \le N_{64} + |Z_\lambda(P_H)| + |Z_E|$ with $|Z_E|\le 139$.
3. **Bit-3 Master Identity, $\mathrm{Herm}_4(\mathbb{F}_4)$ Determinant, and $G=0$ Exclusion:** The five-term trace formula $\det_5(c_3, c_9)$ yields the universal symbolic invariant $c_{85}(a_3,a_4) = 1 + a_3^{34} + a_3^{136} + a_4^{10}$ across all $2^{60}$ maps, immediately excluding all $2^{208}$ maps with $G=(a_3,a_4)=(0,0)$.
4. **$L_G$ Factorization, 15D Hyperplane-Weight Law, $\mathrm{rk}(G)=2$ Exclusion, and $\mathrm{GL}(4,4)$ Collapse:** Across all $4{,}096$ values of $G$, the $1{,}071$ rank-$2$ cases satisfy $|Z_\lambda|\le 30$ (contradicting $30+139 < 170$), while the $3{,}024$ rank-$4$ cases satisfy an exact slack identity forcing $31\le |Z_\lambda|\le 48$, $n_{40,\mathrm{nz}}\le 42$, and $|M_0|\ge 39$, and collapse under $\mu_{85}$-scaling, $T_1(x)=x^4+x^{16}+x^{64}$, and Frobenius-$2$ to **Orbit I** ($(0,1)$, Lean tag `0x100`) and **Orbit II** ($(0,\omega^2)$, Lean tag `0x900`).
5. **Symplectic Quotient, $15+15+6=36$ Triangle Theorem, and Exhaustive Leaf Exclusion:** A $K_8$-gauge quotient reduces $M_0$ to a $40$-bit space invariant under $\mathrm{Sp}(4,4)$. An elementary $15+15+6=36$ symplectic partition theorem proves $|M_0|\ge 37$ forces a non-coplanar symplectic triangle; Witt orbit collapse and $24$-bit RREF reduce Orbit I to $4$ affine slices ($262{,}144$ leaves) and Orbit II to $8$ affine slices ($524{,}288$ leaves, split into $34$ sub-slices), all unconditionally excluded inside the Lean 4.15.0 kernel.

## Directory Layout

- `formalization.yaml` — Machine-readable formalization metadata (`mathlib-initiative/formalization.yaml` schema `v0.4`), documenting exact scope, axioms, fidelity, and alignment.
- `codemeta.json`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Release metadata and MIT license.
- `paper/` — 23-page traditional-mathematics manuscript (`manuscript.tex`, `preamble.tex`, `figures.tex` with 5 TikZ figures, `appendices.tex`, `references.tex`; compiled as `paper.pdf`). Build with `tectonic manuscript.tex` inside `paper/`.
- `lean/` — Comparator-verified Pure-`Init` Lean 4.15.0 formalization (**zero Mathlib**, **zero `sorry`**, **zero `native_decide`**, **zero `set_option`**, **zero custom axioms**):
  - `ChallengeDefs.lean` — Zero-import textbook definitions directly from polynomial multiplication modulo `0x11d` (zero lookup tables).
  - `Challenge.lean` — Comparator specification (`9` flagship 100%-unconditional theorems culminating in `no_8bit_x21_60d_core_apn_bijection`; imports only `ChallengeDefs`).
  - `Solution.lean` — Complete zero-`sorry` proof of all `9` Challenge theorems unifying all `46` standalone modules in `src/` with zero external hypotheses.
  - `comparator.json`, `config.json`, `check_comparator.sh`, `lakefile.toml`, `lean-toolchain` — `leanprover/comparator` configuration and automated parallel build + trusted-base + kernel AST + axiom checker.
  - `src/` — **46 standalone zero-Mathlib Pure-`Init` Lean 4.15.0 proof modules** (`121,823` lines, `9,694` theorems/lemmas): `8` core structural modules (`#30`, `#32`, `#33`, `#34A`, `#34B`, `#34C`, `#35M`, `#36M`), `4` Orbit I (`0x100`) slice certificates (`262,144` leaves), and `34` Orbit II (`0x900`) sub-slice certificates (`524,288` leaves).
- `SHA256SUMS.txt` — Cryptographic SHA-256 manifest covering all Lean files, manuscript sources, compiled PDF, and metadata.
- `verify_all.sh` — Single-command verification script for Lean 4.15.0 Comparator and SHA-256 digests.

## Quick Verification

```bash
chmod +x verify_all.sh lean/check_comparator.sh
LEAN_BIN=lean ./verify_all.sh
```

Or run the Lean Comparator check alone (parallelized across `NJOBS` cores):

```bash
LEAN_BIN=lean NJOBS=8 ./lean/check_comparator.sh
```
