module

public import Mathlib

/-!
# OPEN-059 — Quadratic Logarithmic Growth of Steinerberger's Greedy Torus Sum

Challenge statements for the refutation of Steinerberger's `O(log n)` conjecture
(*Some Open Problems*, Section 23, pp. 25–26) for the greedy energy sequence on
`𝕋 = ℝ/ℤ` with kernel `f(x) = {x}² - {x} + 1/6`.

Starting from an arbitrary point `x 0 : ℝ` and selecting at each step `n ≥ 1`
any global minimizer of `∑_{j=0}^{n-1} f(x - x_j)` (with arbitrary tie-breaking),
the harmonic exponential sum
`S(x, n) = ∑_{ℓ=1}^{n} (1/ℓ) * ‖∑_{j=0}^{n-1} exp(2πi ℓ x_j)‖`
satisfies:

1. `Open059.greedy_refutes_O_log`: `S(x, n)` is not `O(log n)`.
2. `Open059.greedy_limsup_eq`: `limsup_{n → ∞} S(x, n) / (log n)² = 1 / (6 * log 2)`.
-/

@[expose] public section

noncomputable section

namespace Open059

open Finset Filter Topology Real Complex

/-- The 1-periodic Bernoulli kernel `f(x) = {x}² - {x} + 1/6` on `ℝ`. -/
def f (x : ℝ) : ℝ :=
  (Int.fract x) ^ 2 - Int.fract x + 1 / 6

/-- The additive character `e(t) = exp(2πi t)`. -/
def e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

/-- A sequence `x : ℕ → ℝ` is greedy for `f` if at each step `n ≥ 1`, `x n`
    globally minimizes `y ↦ ∑_{j=0}^{n-1} f(y - x j)` (arbitrary tie-breaking). -/
def IsGreedySeq (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ y : ℝ,
    ∑ j ∈ Finset.range n, f (x n - x j) ≤ ∑ j ∈ Finset.range n, f (y - x j)

/-- The weighted exponential sum
    `S(x, n) = ∑_{ℓ=1}^{n} (1/ℓ) * ‖∑_{j=0}^{n-1} e(ℓ x_j)‖`. -/
def S (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 n, (1 / (ℓ : ℝ)) * ‖∑ j ∈ Finset.range n, e ((ℓ : ℝ) * x j)‖

/-- Refutation of the `O(log n)` bound for every greedy sequence (arbitrary
    starting point and arbitrary tie-breaking). -/
theorem greedy_refutes_O_log (x : ℕ → ℝ) (hg : IsGreedySeq x) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → S x n ≤ C * (Real.log (n : ℝ) + 1) := by
  sorry

/-- Exact upper limit for every greedy sequence (arbitrary starting point and
    arbitrary tie-breaking): `limsup_{n → ∞} S(x, n) / (log n)² = 1 / (6 log 2)`. -/
theorem greedy_limsup_eq (x : ℕ → ℝ) (hg : IsGreedySeq x) :
    Filter.limsup (fun n : ℕ => S x n / (Real.log (n : ℝ)) ^ 2) Filter.atTop =
      1 / (6 * Real.log 2) := by
  sorry

end Open059
