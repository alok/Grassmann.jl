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

## Two failures that look like successful results

* **Lost cubic multiplicity.** `(z−8192)((z−8192)²−1)` has roots 8191,
  8192 and 8193. All three Julia APIs and the prior Lean port returned
  8192 three times. Checking the residual of each reported root is
  insufficient: 8192 really is a root. Reconstruct the polynomial instead:
  the correct pairwise sum is 201326591; the bogus triple gives 201326592.
  The old relative comparison erased the depressed cubic coefficient q.
  The port now computes `(3*a₁−a₂²)/9` without snapping small differences
  to zero. This is not a universal conditioning guarantee.
* **Wrong successful inverse.** For `e₁²=1`, take `m=1+t e₁` with
  `t=2⁻¹⁴`. Reversion fixes m, so its reverse product is
  `1+t²+2t e₁`. Comparing the whole coefficient norm to its scalar part
  hides a first-order off-scalar coefficient behind a second-order
  change in the norm. Both implementations used the scalar shortcut:
  `m * inv(m)` had vector coefficient 0.00012207031204525265. The
  optional grade-based solver now compares the off-scalar norm directly and
  rejects this unsupported shortcut. The existing `invMetricLinear?`
  still finds a two-sided inverse; algebraically it is
  `(1−t e₁)/(1−t²)`.

The Lean regression file checks all three root APIs, a true translated
triple as a control, and the mixed-grade inverse with both inverse APIs.
The [Julia probe](../oracle/probes/shifted_cubic_and_mixed_inverse.jl)
reproduces the old behavior.

## A dense logarithm can stop with more than 17 units of error

Embed the positive scalar `2^-40` as an eight-coefficient multivector in
signature `+-+`, or a four-coefficient even spinor in that signature.
Both forms in native Julia v0.8.47 return `-10.480503180916056`; both
Lean series returned the same to six decimal places. The reference is `-40 log(2) = -27.725887222397812`.
The Julia controls at 1 and 1/2 give 0 and -0.6931471795482411, respectively.

This is not merely rounding error: the Möbius transform `w=(x-1)/(x+1)`
has `|w|<1`, so the finite odd-power sum through denominator 9999 has
magnitude at most `2 Σ_{j=0}^{4999} 1/(2j+1) ≤ 2+log(9999) < 11.211`
by an integral comparison. Raising floating-point precision alone would
not repair this example.

Run `julia --project oracle/probes/dense_scalar_log.jl` with the pinned
upstream Julia package (the probe asserts the bad value, not the fix).
The Lean regression verifies both static representations: 1, 1/2, and
the reciprocal pair `2^(-40)` and `2^40`. It also checks a small
nonzero bivector stays on the generic path, and that the inverse failure
at -1 is preserved. The patch changes only the static logarithm entry
points on positive finite pure scalars. It does not fix convergence for
general multivectors, the dynamic API, or `log1p`.
