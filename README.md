# Nowhere-Vanishing Fourier Transform Is Not Necessary for $L^1$ Translate-Approximation of Radial Averages (`mo-92533`)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-blue)](lean/lean-toolchain)
[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/radial-average-l1-fourier-disproof/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/radial-average-l1-fourier-disproof/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24774195.svg)](https://doi.org/10.5281/zenodo.24774195)
[![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-green.svg)](LICENSE)

Formally verified Lean 4 disproof (`OMA.disproof` for `OMA.S_mo_92533.main`), companion preprint, independent pure-Python verifier, and primary-source prior-art audit addressing [MathOverflow Question 92533](https://mathoverflow.net/questions/92533) (*"Do the translates of integrable function approximate its radial part?"*, posed by `spr` on March 29, 2012 and formalized in Lean 4 by `@AndrewG179` in `lefttosolve2/open-math-agents`).

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_92533.lean`](lean/OMAStatements/S_mo_92533.lean) (third-party frozen statement by `@AndrewG179`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main : ∀ (n : ℕ) (_ : 0 < n) (μ : Measure (Rot n))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : V n → ℂ),
    Integrable f →
    (∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → ℂ) (v : Fin m → V n),
      (∫ x, ‖radial μ f x - ∑ j, c j * f (x + v j)‖) < ε) →
    ∀ ξ : V n, fourier f ξ ≠ 0 := by sorry
```

## Main Result

By Wiener's Tauberian theorem (1932), a nowhere-vanishing Fourier transform $\widehat{f}$ guarantees that the closed linear span $I_f = \overline{\operatorname{span}\{\tau_v f : v \in \mathbb{R}^n\}}^{L^1(\mathbb{R}^n)}$ equals all of $L^1(\mathbb{R}^n)$ and hence contains the $\mathrm{SO}(n)$-radial average $\mathcal{R}_\mu(f)(x) = \int_{\mathrm{SO}(n)} f(Rx)\,d\mu(R)$.

We formally certify (`OMA.disproof`) that a nowhere-vanishing Fourier transform is **not necessary**:

- **Lean 4 Witness (`lean/mo-92533.lean`)**: $n = 1$, normalized Haar measure $\mu_1 = \delta_1$ on $\mathrm{SO}(1) = \{I_1\}$, and the nonzero indicator function $f_1(x) = \mathbf{1}_{[0,1]}(x_0) \in L^1(\mathbb{R}^1)$ ($\|f_1\|_{L^1} = 1$). Then $\mathcal{R}_{\mu_1}(f_1) = f_1$ (approximated with $L^1$ error $0 < \varepsilon$ by the single translate $m = 1, c_0 = 1, v_0 = 0$), while $\widehat{f_1}(1) = \int_0^1 e^{-2\pi i t}\,dt = 0$.
- **Higher-Dimensional & Non-Radial Extensions (Preprint Sections 4–5)**: We show the failure of necessity is not a 1D artifact—it holds in every dimension $n \ge 1$ via $\mathrm{O}(1)$-even boxes $\mathbf{1}_{[-1/2,1/2]}$, $\mathrm{SO}(n)$-radial unit ball indicators $\mathbf{1}_{B_n}$ (Bessel zero spheres $J_{n/2}(2\pi\|\xi\|_2) = 0$), and genuinely **non-radial** functions such as shifted ball indicators $\mathbf{1}_{B_n}(x - x_0)$ and convolutions $h * \mathbf{1}_{B_n}$. We also analyze the broader minimal-condition problem via Fourier hull inclusion $Z(\widehat{f}) \subseteq Z(\mathcal{R}(\widehat{f}))$, Hahn–Banach annihilators, and the failure of spectral synthesis for spheres in $\mathbb{R}^n$ ($n \ge 3$) due to Schwartz (1948) and Malliavin (1959).

## Artifact Integrity & Verification Summary

| Artifact | Lines | Bytes | SHA-256 |
| --- | ---: | ---: | --- |
| [`lean/mo-92533.lean`](lean/mo-92533.lean) | 127 | 5,603 | `134d53ab7da840226680e06adc23c1dc61b2d8ecd429b9076bc1f7d9ff74b231` |
| [`lean/OMAStatements/S_mo_92533.lean`](lean/OMAStatements/S_mo_92533.lean) | 30 | 1,267 | `80fd709c529a8f4f9c897a728018755bdf9e5a1d3ed0536f3fd4409bbfa767c2` |

- **Lean 4 kernel verification**: `v4.33.1` + Mathlib; `8` theorems/lemmas, `2` definitions; zero `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Independent Python verifier (`scripts/01_verify_artifact.py`)**: pure Python 3 standard library (`0.19 s`), independently verifying static Lean hygiene, the exact Lean witness $f_1$, Bessel zero spheres of $\mathbf{1}_{B_2}$ ($r_1 \approx 0.609835$) and $\mathbf{1}_{B_3}$ ($r_1 \approx 0.715148$), and explicit $O(K^{-1})$ $L^1$-convergence for the strictly non-radial $\mathbb{R}^2$ witness $f_{\mathrm{shift}}(x) = \mathbf{1}_{B_2}(x - (1,0))$ ($\|f_{\mathrm{shift}} - \mathcal{R}(f_{\mathrm{shift}})\|_{L^1} \approx 4.417951$).

## Scope & Methodology Disclosure

- **Catalog Tier**: `literal_note` (Literal Disproof / Technical Note)
- **Statement Fidelity**: SCOPE CAVEAT: Refutes OMA.S_mo_92533.main at n = 1 using indicator 1_{[0,1]} where SO(1) is trivial (higher-dimensional ball indicators also refute it).
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_92533.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Structure

```text
.
├── CITATION.cff                     # Machine-readable citation metadata
├── LICENSE                          # Dual license: MIT (code/Lean) + CC-BY-4.0 (paper/docs)
├── Makefile                         # One-command reproducible verification & build targets
├── .zenodo.json                     # Zenodo deposition metadata (9-author ORCID roster)
├── lean/
│   ├── lean-toolchain               # Pinned Lean 4 toolchain (v4.33.1)
│   ├── lakefile.toml                # Pinned Mathlib dependency
│   ├── mo-92533.lean                # Kernel-verified Lean 4 disproof (OMA.disproof)
│   └── OMAStatements/
│       └── S_mo_92533.lean          # Upstream Lean 4 problem statement
├── paper/
│   ├── main.tex                     # Preprint LaTeX source with TikZ vector figures
│   ├── refs.bib                     # Crossref-verified BibTeX bibliography
│   └── main.pdf                     # Compiled preprint PDF
├── scripts/
│   ├── 01_verify_artifact.py        # Stage 1: Independent pure-stdlib Python verifier
│   ├── 02_prior_art_audit.py        # Stage 2: Primary-source prior-art & DOI audit
│   ├── 03_review_harness.py         # Stage 3: Claim-evidence & Zenodo readiness harness
│   ├── 04_build_paper.py            # Stage 4: Tectonic LaTeX build & preview renderer
│   └── 05_publish_zenodo.py         # Stage 5: Zenodo deposition helper
└── reports/
    ├── verification_report.json     # Stage 1 deterministic verification certificate
    ├── prior_art_report.json        # Stage 2 timestamped prior-art audit
    └── review_harness_report.json   # Stage 3 automated review & readiness scorecard
```

## Quick Reproduction

```bash
make verify   # Run independent pure-Python verifier -> reports/verification_report.json
make paper    # Compile paper/main.tex via tectonic -> paper/main.pdf
make audit    # Run claim-evidence + Zenodo readiness harness -> reports/review_harness_report.json
```

## Authors

**litangking** (corresponding: `dinglitangking@gmail.com`), **yv bian**, **hanhai bei**, **freeman**, **12gg**, **YAN SANG**, **JKLORI**, **zorda**, and **Jasm1ne** — *Litang Academic Club (理塘学术俱乐部)*.
