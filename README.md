# Dimension-4 Symplectic PPT-Squared Resolution and Balanced CCNR Bounds (Open Quantum Problem 38)

[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` formalization advancing **Open Quantum Problem 38** (Christandl's **PPT-squared conjecture**, open in dimension $d = 4$). Proves unconditionally that the composition `link (model a b c) (model d e f)` of **any two PPT maps** in the 3-parameter $U\mathrm{Sp}(4)$ symplectic / Werner / isotropic / Breuer–Hall Choi family in dimension $d = 4$ is separable (entanglement-breaking) via an explicit 4-phase rank-1 product decomposition, establishes general finite-dimensional dual CCNR / realignment impenetrability for balanced PPT compositions, and proves polarized symplectic Gram and Breuer–Hall gap inequalities.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

- `dim4_symplectic_ppt_composition_separable` — unconditional `PPT^2` separability (`Sep (link A B)`) across the entire 3-parameter `d = 4` symplectic Choi family.
- `dim4_symplectic_composition_law_and_breuer_ray` — exact bilinear composition law and Breuer–Hall bound-entangled ray closure (`s, t ∈ [0, 1]`).
- `balanced_ppt_ccnr_realignment_bound` — general finite-dimensional dual CCNR / realignment bound for balanced `PPT` compositions.
- `symplectic_frame_polarized_star_and_purity_bound` — polarized symplectic Gram inequality, Breuer–Hall gap nonnegativity, and Frobenius star bound.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `Oqp38SymplecticPptSquared/Defs.lean` — shared transparent definitions matching `Challenge.lean` definitionally.
- `Oqp38SymplecticPptSquared/Core.lean` — complete machine-checked proof development (`0 sorry`, `0 native_decide`).
- `Oqp38SymplecticPptSquared.lean` — top-level bridge connecting `Oqp38SymplecticPptSquared/Core.lean` to the `Challenge.lean` surface.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
