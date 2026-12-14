# Integer polynomial weights for multipoint root finding at every depth

Amos Poznanski · [Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Background](https://doi.org/10.1007/s12346-022-00572-3)

One sequence of integer polynomials in successive residual ratios gives local order at least 2^(d+1) after d+1 steps at a simple root. The same sequence works for real functions of class C^(d+2) and complex analytic functions. In the complex case the normalized error has a finite limit.

## Proof idea

The construction reuses the derivative at the starting point. Inverse interpolation expresses the missing correction in terms of residuals. Weighting each new ratio by the expected order of its predecessor lets the proof discard high-degree terms while preserving the next error estimate.

## What Lean checks

- `Varona.integer_weights` — Uniform estimates with one sequence for all depths.

The complex limit may be zero. The selected statement covers existence, the first three weights, weighted degree bounds and local convergence. It leaves out the full converse, generic exact order and the separate order-64 coefficient table.

[Challenge.lean](Challenge.lean) defines the problem independently of [Solution.lean](Solution.lean). Each deliberate `sorry` in the challenge marks a target for Comparator. The solution contains the proofs. Section headings in the combined solution identify the earlier modules mentioned in the manuscript.

## Reproduce the checks

Use the pinned Lean and Mathlib versions in this repository. On Linux with elan, git, Python 3 and bubblewrap installed, run

```sh
lake exe cache get
lake build
bash verify-comparator.sh
```

The script uses Lean's Comparator and the bundled NanoDa and con-ron kernels. The GitHub Actions workflow runs the separate Palomar mechanical preflight. A local check alone does not establish registration.

[Supplementary computations](Supplement.zip) accompany the written argument. The [order-64 example](Order64.pdf) illustrates the construction. The supplement includes its coefficients and Python scripts under `Order64/` and the earlier checks under `Audit/`. These are separate from the Lean proof.

## Authorship and review

OpenAI ChatGPT and Codex assisted substantially with the mathematical arguments, computations, Lean proofs, checks and writing. Amos Poznanski directed the research. Specific model versions for the earlier work were not consistently recorded. The manuscript is a preprint. No independent peer review, priority or endorsement is claimed. [Formalization metadata](formalization.yaml) records the correspondence to the paper.

Copyright 2026 Amos Poznanski. Released under the [Apache License 2.0](LICENSE).
