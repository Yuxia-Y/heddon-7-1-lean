# The unit-square cut-rank problem in Lean 4

[中文说明](README.zh-CN.md) · [中文证明 PDF](Heddon_7_1_Lean.pdf) · [Single-file proof](standalone/Standalone.lean) · [Statement check](StatementCheck.lean)

This repository gives a Lean formalization of a proposed solution to Conjecture 7.1 and the accompanying question on equality in Chris Heddon's [*Exact Direct-Sum Defects of the Planar Cut-Rank Integral on the Unit Square*](https://hexagonmath.org/pdf/2612.02431v1#page=26), Hexagon 2612.02431v1. It concerns the real face relaxation of the maximum defect on the unit square.

For every real $d>1$ and integer $m\ge 3$, the formalized maximum is

$$
\max_{X\in F(\log d)^m} G_m(X)
=2\log m+\max\{\Phi_{\mathrm{match}}(d,m),\Phi_{\mathrm{side}}(d,m)\}.
$$

Every maximizing tuple of six-coordinate profiles belongs to a single winning family and satisfies its optimal count conditions. At a tie either pure family is allowed. A mixture cannot attain the maximum.

## Where to start

| Declaration | Content |
| --- | --- |
| [`Square.heddon_7_1`](Heddon.lean) | The upper bound and its attainment, expressed using `IsGreatest`. |
| [`Square.heddon_equality`](Heddon.lean) | Necessary and sufficient conditions for a maximizing profile tuple. |
| [`Paper.row_major`](StatementCheck.lean) | Restatement in the paper's indexing convention and proof by transposition. |

The main statements have only the stated hypotheses on $m$ and $d$. The table bounds used in the proof are checked in Lean. The Python finite arithmetic script is an independent cross-check. Neither the spectral objective nor tensor realization over arbitrary fields is formalized here.

## Reproduce

Lean **4.24.0** and Mathlib **v4.24.0** are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). With Elan, Git and Python 3 installed, run the following in the repository root.

```sh
lake update
lake exe cache get
lake build Heddon
lake env lean Verify.lean
lake env lean StatementCheck.lean
lake env python3 replay.py
```

Alternatively, after fetching Mathlib, check the self-contained proof source in one invocation.

```sh
lake env lean -j2 standalone/Standalone.lean
```

The [axiom report](logs/axioms.log) and [kernel replay log](logs/kernel-replay.log) cover the main project. [TieReduction.lean](TieReduction.lean) only establishes an auxiliary power identity and nondegeneracy conditions. The Chinese note invokes Gelfond–Schneider separately for its transcendence corollary. Neither main theorem depends on that corollary.

## Provenance and review

The proof, Lean code and accompanying write-up were developed with OpenAI ChatGPT and Codex. The source preprint introduced the problem and proved the integer-cap result. This project is an independent follow-up. The formal statements have been checked with Lean. External mathematical review of their correspondence with the source problem and verification of priority remain open.
