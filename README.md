# Dimension-4 Symplectic PPT-Squared Separability and Breuer–Hall Ray Closure (Open Quantum Problem 38)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634308.svg)](https://doi.org/10.5281/zenodo.25634308)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked `Lean 4.37.1` formalization (first presentation of this constructive decomposition, recorded as `original-proof` in `formalization.yaml`) advancing **Open Quantum Problem 38** (Christandl's **PPT-squared conjecture**, open in general for dimension $d = 4$). Proves unconditionally that the Choi link composition `link (model a b c) (model d e f)` of **any two PPT Choi operators** in the 3-parameter $U\mathrm{Sp}(4)$-covariant symplectic / Werner / isotropic / Breuer–Hall family on $\mathbb{C}^4 \otimes \mathbb{C}^4$ belongs to the separable rank-1 product cone `Sep` (characterizing entanglement-breaking superoperators upon trace-preservation normalization), together with the exact bilinear Choi link-composition law and unconditional separability of `link (breuer t) (breuer s)` across all $s, t \in [0, 1]$ along the Breuer–Hall ray `breuer t = model 1 t t`.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`s in proof modules, `0` `native_decide`)
- **License:** Apache-2.0

---

## Scope and Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`dim4_symplectic_ppt_composition_separable`** — Proves unconditionally for all real parameters `a, b, c, d, e, f : ℝ` (and equivalently for all `A, B : Ch` satisfying `InSymplecticFamily`) that `PPT A → PPT B → Sep (link A B)`, via an explicit 4-phase rank-1 tensor-product decomposition. *(Choi operators in `Ch := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ` are unnormalized $4 \times 4$ bipartite operators under the Choi–Jamiołkowski link product `link A B i j k l = ∑_{r, s} A i j r s * B r s k l`, specializing to quantum channels when trace-preserving; the full-algebra $d = 4$ `PPT^2` conjecture outside the 3-parameter symplectic family remains open.)*
2. **`dim4_symplectic_composition_law_and_breuer_ray`** — Proves the exact bilinear multiplication formula
   $$\operatorname{link}(\mathrm{model}(a, b, c), \mathrm{model}(d, e, f)) = \mathrm{model}\bigl(4ad + a(e+f) + d(b+c),\; be + cf,\; bf + ce\bigr)$$
   for all `a, b, c, d, e, f : ℝ`, and proves `Sep (link (breuer t) (breuer s))` across the entire parameter square `s, t ∈ [0, 1]` of `breuer t = model 1 t t` (which includes the `PPT` bound-entangled Breuer–Hall parameter point $t = 1/3$).

---

## References

- M. Christandl, *"Open Quantum Problem 38: The PPT-squared conjecture"*, IQOQI Vienna Open Quantum Problems List.
- H.-P. Breuer, *"Optimal Entanglement Criterion for Mixed Quantum States"*, Phys. Rev. Lett. **97**, 080501 (2006).
- W. Hall, *"A new class of positive maps on matrices"*, Phys. Rev. A **74**, 052320 (2006).
- S. Singh and I. Nechita, *"PPT² conjecture holds for all Choi-type maps"*, Ann. Henri Poincaré **23**, 3311–3329 (2022), `arXiv:2010.07898`.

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
