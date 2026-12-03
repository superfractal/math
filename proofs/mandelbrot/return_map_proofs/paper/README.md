# LaTeX Manuscript: Verified Return-Map Series Skip and Logarithmic Multi-Periodic Compression

This directory contains the ACM SIGPLAN 10pt two-column LaTeX draft corresponding to the 11 main theorems (60 individually audited Lean 4 theorems and lemmas across 159 declarations) in `../RmProofs/` (Tier 1 + Blocks A--D, excluding GPU Tile-Local SA and period-prediction heuristics).

## Structure

- `main.tex` — Master document (`\documentclass[sigplan,10pt,nonacm]{acmart}`)
- `references.bib` — Programmatically verified bibliography (18 entries, zero hallucinated references)
- `figures/fig_architecture.tex` — Vector TikZ system architecture diagram (Fig. 1)
- `figures/fig_at_coupling.tex` — Vector TikZ RFF-MPA to AT coupling diagram (Fig. 2)
- `sections/00_abstract.tex` — 5-sentence abstract
- `sections/01_intro.tex` — Problem, Challenges `C1--C5`, Thesis, Contributions `1--5`
- `sections/02_background.tex` — Definitions (Perturbation, FPG, MPA != BLA, SRPC) & Observations `O1--O3`
- `sections/03_design.tex` — Architecture, Theorems `3.1--3.11`, Algorithms 1--2, Design Alternatives Table
- `sections/04_implementation.tex` — C++20/GMP/Vulkan prototype & Lean 4 formalization trust base
- `sections/05_evaluation.tex` — Desktop evaluation protocol with explicit `\tbd{...}` slots for controlled measurements (`E1--E5`)
- `sections/06_related.tex` — Methodologically grouped related work + comparison table
- `sections/07_conclusion.tex` — Conclusion, limitations, acknowledgments, and artifact availability
- `sections/appendix_theorems.tex` — Full 60-entry (11 main theorems) Lean-to-C++/GLSL traceability table

## Building the PDF

Requires a TeX distribution with `acmart`, `tikz`, `algorithm`, `algorithmic`, `cleveref`, and `bibtex` (e.g., TeX Live 2024+, MiKTeX, or Overleaf):

```bash
latexmk -pdf main.tex
```

Or without `latexmk`:

```bash
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Replacing Evaluation Placeholders

Search for `\tbd{` across `sections/` after running the controlled desktop benchmark suite (`E1--E5`) over the locations in `loc/` and generating vector data charts via `academic-plotting`.
