> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# triangle-free-srg-lean

Standalone, zero-import Lean `4.37.1` partial formalization for the Eighth Triangle-Free Strongly Regular Graph problem (`google-deepmind/formal-conjectures#12900` / `#12901`, Godsil 1995 Problem 2.1), including a complete unconditional proof of the **Hoffman-Singleton degree theorem (`k in {2, 3, 7, 57}`)**.

- **File:** `TriangleFreeSRG.lean` (`210` lines, `9,297` bytes)
- **SHA256:** `9413f2a2ce36c5f939542197954dff59110ab7cb052a8852a7bf1debee15813e`
- **Dependencies:** None (zero Mathlib, zero Std, zero `set_option`, zero `sorry` placeholders, zero `native_decide`)
- **Author:** [@staccoverflow](https://x.com/staccoverflow)
- **License:** MIT

## Build & Verify

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false TriangleFreeSRG.lean
```

Compiles with exit code `0`, `0` errors, `0` warnings.

## Proved Theorems (`namespace TriangleFreeSRG`)

All `4/4` headline theorems use only the standard 3 axioms `[propext, Classical.choice, Quot.sound]`:

- `hoffman_singleton_degrees`: for every `k >= 2`, any feasible Moore graph `srg(k^2 + 1, k, 0, 1)` satisfies `k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57`.
- `mu_two_param`: for any feasible `srg(n, k, 0, 2)`, there exists `s >= 2` such that `k = s * s + 1` and `2 * (n - k - 1) = k * (k - 1)`.
- `all_seven_known_feasible`: verifies exact parameter feasibility for all `7` known connected triangle-free SRGs (`(5, 2, 1), (10, 3, 1), (16, 5, 2), (50, 7, 1), (56, 10, 2), (77, 16, 4), (100, 22, 6)`).
- `open_cases_feasible`: verifies exact parameter feasibility for the open cases `(162, 21, 3)`, `(210, 33, 6)`, and Moore `M_57` `(3250, 57, 1)`.

*(Docstring note: inline comments on `all_seven_known_feasible` and `open_cases_feasible` mention `0` axioms; `#print axioms` reports the standard 3 axioms `[propext, Classical.choice, Quot.sound]`. The audited `.lean` file is kept byte-for-byte unchanged.)*

## Scope (Honest)

Existence of an eighth connected triangle-free SRG (including `M_57` and `srg(162, 21, 0, 3)`) remains open.
