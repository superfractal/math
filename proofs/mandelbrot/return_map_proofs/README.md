# rm_proofs — Lean 4 Formal Verification & Manuscript for RFF_Ultra

Machine-checked **Lean 4 + Mathlib** proofs (`RmProofs/`) and the companion **ACM SIGPLAN** LaTeX manuscript (`paper/`) verifying the core mathematical algorithms of **RFF_Ultra** (a fork of Merutilm's [RFF 2.0](https://github.com/Merutilm/RFF-2.0)).

## Verification Summary

- **Toolchain:** Lean `v4.37.0-rc1` + Mathlib (`lakefile.toml`, `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`)
- **Full build:** `lake build` — 4,387 jobs, **0 errors**, **0 Mathlib linter warnings**, **0 `sorry`**
- **Proof size:** **3,464 lines**, **159 `theorem` declarations** backing **11 main theorems** via **60 individually audited theorems and lemmas** (all 60 verified via `lean_verify` with `scan_source = true`: `trust: "standard"`, `non_standard_axioms: []`, `warnings: []`, using only `propext`, `Classical.choice`, and `Quot.sound`)
- **Non-vacuity:** Concrete `ℕ`, `ℚ`, `ℝ`, and `ℂ` instantiations in `RmProofs/Audit.lean`

### Covered Subsystems (Tier 1 + Blocks A–D)

| Module | Scope | Theorems |
| :--- | :--- | ---: |
| `RmProofs/Trunc.lean` | Truncated polynomial ring algebra (`trunc`, `scaleX`, `quadPoly`, Taylor deg-2) | 53 |
| `RmProofs/ReturnMap.lean` | Return-Map polynomial $G_p(z^2)$, FPG decomposition, analytic derivative bridge, exact $O(1)$ MPA extraction & SRPC error bounds | 26 |
| `RmProofs/ParallelJetAndPromotion.lean` | Parallel chunk jet composition & hierarchical promotion ($G_p \to G_{mp}$) | 21 |
| `RmProofs/InteriorReconstruction.lean` | $L_0$ perturbation & divided-difference `diffRatio` interior orbit reconstruction | 8 |
| `RmProofs/SeriesCompose.lean` | Symmetric squaring, Karatsuba truncated multiplication, Horner & Brent–Kung composition | 12 |
| `RmProofs/MPACompression.lean` | **Block A:** $O(\log U)$ SRPC `pull`/`rebase`/`generateCompressionInfo` equivalence, `PAGenerator::merge` soundness & level guard | 11 |
| `RmProofs/SafetyGuards.lean` | **Block B:** Tier-2 runtime safety guards (`innerFpgBound ≤ 0.5`, direct SRPC relative deviation, jump-crossing factor-2 updates) | 5 |
| `RmProofs/MinibrotLocator.lean` | **Block C:** Analytic parameter derivative $\frac{d}{dc} f_c^{[p]}(0) = B_p$, return-map jumps, scaled Newton & secant invariance/exactness | 6 |
| `RmProofs/ApproximationTransform.lean` | **Block D:** Coupling RFF's `PERTURBATION_REQ = 2` MPA tables to Approximation Transform (AT), $k$-step conjugacy, inverse recovery, escape-radius equivalence, Reference-Reuse view-offset folding, GMP residual reconstruction, analytic AT derivative guard soundness & Dekker split algebraic exactness | 17 |
| `RmProofs/Audit.lean` | Concrete non-vacuity checks over `ℕ`, `ℚ`, `ℝ`, `ℂ` | — |

> **Explicit Scope Exclusions:** GPU Tile-Local Series Approximation, post-reference Minibrot Period Prediction, and heuristic build/promotion triggers are excluded from this formal verification artifact.

## Manuscript (`paper/`)

- `paper/main.tex` — ACM SIGPLAN 10pt two-column LaTeX source (sections in `paper/sections/`, TikZ diagrams in `paper/figures/`, verified bibliography in `paper/references.bib`)
- `paper/main.pdf` — Compiled manuscript (rebuild via `latexmk` after editing `paper/sections/`; Appendix A provides the complete 60-entry Lean-to-C++/GLSL traceability table)

## Building

```bash
# Verify all Lean 4 proofs
lake build

# Rebuild the paper PDF (TeX Live / MiKTeX / Tectonic)
cd paper && latexmk -pdf main.tex
```

## License & Attribution

Released under the **GNU General Public License v3.0 or later** (`LICENSE`); see [`NOTICE`](NOTICE) for complete third-party attributions.

- **RFF 2.0** by Merutilm (GNU GPL v3.0): base Multi-Periodic Approximation (MPA), Fast-Period-Guessing (FPG), SRPC, and STMS architecture.
- **FractalShark** by Matthew Renzelmann (GNU GPL v3.0) and **Imagina** by Zhuoran Yu (GNU AGPL v3.0): Approximation Transform (AT) conjugacy formalized in `RmProofs/ApproximationTransform.lean`.
- **Fractadyne** by Rithea Hong (`WindySnowOwl`, <https://github.com/WindySnowOwl/fractadyne>, `Copyright (c) 2026 Rithea Hong`, dual-licensed `MIT OR Apache-2.0`): 33 of the 37 benchmark `.rfl` files in `location/` (`01`–`07`, `09`–`34`) are adapted from Fractadyne's `bench-kit/` corpus under the MIT License (full license text in [`location/LICENSE-FRACTADYNE-MIT`](location/LICENSE-FRACTADYNE-MIT); file-by-file provenance in [`NOTICE`](NOTICE)). The remaining 4 files (`35-mandelbrot.rfl`, `36-e2792.rfl`, `37-period_6e10.rfl`, `38-AT.rfl`) are original to this repository.
