# Independent regressions: roots and null inverses

These are separate from the [dense exponential](EXPONENTIAL_REGRESSION.md).
All three cases reproduce at upstream Grassmann.jl 0.8.47, commit
`32363502c669f199e9a97ba30e4cbb340f526a4d`, on Julia 1.12.2.

| Witness | Old Lean and Julia | Expected |
|---|---|---|
| Monic z², general / real / complex | zero and NaN | two zero roots |
| Real-only z³+1 | three zeros (each has residual 1) | reject the all-real request |
| Inverse of n=e₁+e₂ in signature `+-` | division by zero (Lean returned `some`; Julia returned non-finite coefficients) | `none` in Lean's partial inverse |

* **Quadratic:** the cancellation-resistant formula gets one root from the other by
  dividing. When the constant term is zero, factor z(z+a₁) directly; do not divide by
  the double zero. The patch keeps the tested real ordering for z(z±2).
* **Cubic:** z³+1=(z+1)(z²−z+1), and z²−z+1=(z−½)²+¾ is positive
  on the reals. Its only real root is −1; the unrestricted routine finds the
  correct non-real pair. The real-only path incorrectly takes the zero-radius
  Viète branch when the depressed cubic parameter q=0 but r≠0. Now it rejects
  that case, while z³ and (z−1)³ still yield triple roots.
* **Inverse:** e₁²=1, e₂²=−1 and e₁e₂+e₂e₁=0, so n²=0. If nu=1,
  associativity gives n=n(nu)=(n²)u=0, a contradiction. Lean checks that
  algebraic implication separately from the Float tests. The optional inverse
  now rejects a zero denominator, including its fast path, rather than
  claiming success. This does not turn the grade-based algorithm into a
  general inverse solver, or certify numerical stability near singularity.

```sh
lake build --wfail Tests.Grassmann.AlgebraRegression
lake env lean --run Tests/Grassmann/AlgebraRegressionMain.lean
julia --startup-file=no --project=oracle oracle/probes/roots_and_null_inverse.jl
```

The Julia probe intentionally checks for the old behavior. No changes were
made to upstream.
