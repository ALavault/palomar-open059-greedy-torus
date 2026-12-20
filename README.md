# OPEN-059: Exact quadratic logarithmic growth of Steinerberger's greedy torus sum

Standalone Palomar-format Lean 4 (`v4.36.0`) / Mathlib (`v4.36.0`) package refuting the
`O(log n)` conjecture in Stefan Steinerberger's *Some Open Problems* (Section 23, pp. 25–26)
for the greedy energy sequence on `T = R/Z` with kernel `f(x) = {x}^2 - {x} + 1/6`.

## Files

- `Challenge.lean` (`namespace Open059`): clean definitions `f`, `e`, `IsGreedySeq`, `S`
  (zero `sorry`) and target statements `greedy_refutes_O_log` and `greedy_limsup_eq`
  (`:= by sorry`).
- `Solution.lean` (`namespace Open059`): self-contained proof with zero `sorry`, zero `admit`,
  zero custom axioms, and zero `native_decide`.
- `comparator.json`: Palomar comparator manifest (`enable_nanoda: true`, permitted axioms
  `propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml`: formalization metadata (`v0.4`).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: pinned Lean/Mathlib build configuration.

## Main Theorems

For every `x : ℕ → ℝ` satisfying `Open059.IsGreedySeq x` (arbitrary starting point `x 0` and
arbitrary tie-breaking among global minimizers):

1. `Open059.greedy_refutes_O_log`:
   ```lean
   ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → S x n ≤ C * (Real.log (n : ℝ) + 1)
   ```
2. `Open059.greedy_limsup_eq`:
   ```lean
   Filter.limsup (fun n : ℕ => S x n / (Real.log (n : ℝ)) ^ 2) Filter.atTop =
     1 / (6 * Real.log 2)
   ```

Also proved inside `Solution.lean`: the exact dyadic grid identity (`dyadic_grid_sum_f`),
the nested dyadic prefix invariant (`greedy_has_dyadic_prefix`), the exact Fourier modulus
formula (`greedy_fourier_modulus`), `S(x, 2^m) = 1` for `m ≥ 1` (`greedy_S_pow_two`),
the uniform upper bound (`greedy_S_upper_bound`), and the matching lower bound along
`n_m = (4^m - 1) / 3` (`greedy_S_subseq_lower_bound`).

## Verification

Run `lake build` in this directory. Both main theorems use only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.

## Provenance & Archival
- **Zenodo permanent archive**: https://doi.org/10.5281/zenodo.25440145
- **Hexagon**: hexagon:2612.04727v1
- **Source repository**: https://github.com/ALavault/open100
- **Author / maintainer**: Antoine Lavault
- **License**: `Apache-2.0` (see [`LICENSE`](LICENSE))
- **Lean toolchain**: `leanprover/lean4:v4.36.0` (`module` system enabled)

## Build & Verification

```sh
lake build Challenge Solution
```

Both `Challenge.lean` and `Solution.lean` use Lean 4's `module` system (`public import`,
`public section`, `@[expose]` on compared definitions). Mechanical preflight is configured
in [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml),
pinned to `PalomarRegistry/PalomarSubmission@c18d9ea8e9c24a9e334bc0e6c0900b241162ea92`.
