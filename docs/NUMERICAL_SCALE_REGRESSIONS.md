# Two numerical-range regressions with exact controls

These are independent of the prior Taylor stopping-rule, cubic multiplicity and
true null-inverse failures. The original implementation is
[Michael Reed’s Grassmann.jl](https://github.com/chakravala/Grassmann.jl). Reproduced
with upstream commit `32363502c669f199e9a97ba30e4cbb340f526a4d` (Grassmann 0.8.47,
Julia 1.12.2, DirectSum 0.8.22) and Lean 4.36.0 before this change at
`b98bf5ef49eaa36e6a8fda41dd0ac8993f75a782`.

## 1. Finite quadratic roots with a nonfinite discriminant

Coefficients below are in ascending order, for `z² + a₁z + a₀`. The first
three reference pairs can be checked exactly by multiplication and addition
of the integer powers of two; no floating residual is required.

| Coefficients | Exact roots | Both old general APIs |
| --- | --- | --- |
| `[2^1000, -(2^520+2^480)]` | `[2^480, 2^520]` | zero and positive infinity |
| `[-2^1022, 0]` | `[-2^511, 2^511]` | negative infinity and zero |
| `[2^1022, -2^512]` | two copies of `2^511` | two NaNs |
| `[2^1022, 0]` | `[-i*2^511, i*2^511]` | imaginary infinity and zero |

The Lean degree-two wrappers use a shared fallback only when both inputs are
finite and the ordinary discriminant is not. They form the discriminant
of the half-linear coefficient at scale `2^512`, recover the large real
root without subtracting nearly equal terms and use Viète for the other,
or construct the complex conjugates directly. The real-only path still
rejects the nonreal example. This is not a correctly rounded solver for
arbitrary finite coefficients, nor a fix for loss of precision with a
finite discriminant.

## 2. A finite blade inverse with an unrepresentable intermediate square

In signature `+-`, take the explicitly dense input `m = 2^-600 e₁`.
The mathematical inverse is `2^600 e₁`, since `e₁²=1`. The two products
are exactly the unit in Float64 with that candidate. But directly forming
`(~m)m` squares the coefficient, rounding it to zero. The old Lean dense
generic and fast optional APIs return none; Julia's dense inverse contains
NaNs and an infinite coefficient. Scaling the input the other way to
`2^600 e₁` overflows the intermediate: Lean declines it, Julia returns zero.

The patch normalizes by the sole nonzero coefficient on the exceptional
path, computes the reverse product at unit scale, and divides the inverse
by the coefficient again. It checks for an exactly scalar nonzero
normalized product and a finite nonzero output. Negative-metric `e₂` and
even spinor `e₁₂` exercise the sign and reversion. Genuine null inputs
are still rejected; so is a tested tiny blade whose reciprocal is outside
Float64. Mixed elements and finite nonzero but inaccurate denominators
are outside the new fallback.

## Reproducibility

- Run the inherited behavior diagnostic with the upstream package and
  dependencies active: `julia --startup-file=no oracle/probes/numerical_scale.jl`.
  On Julia 1.12 use normal package precompilation; disabling it can hit
  an unrelated generated-function world-age error during multiplication.
- Build `lake build +Tests.Grassmann.AlgebraRegression +Tests.Grassmann.ExpRegression`.
  Run each separately with `lake env lean --run Tests/Grassmann/AlgebraRegressionMain.lean`
  and `lake env lean --run Tests/Grassmann/ExpRegressionMain.lean`.
- Here: 47 algebra and 152 exponential checks passed; all 534 calls across
  178 archived root inputs had identical result type, binary64 bits and
  error classification before and after this patch. No full-suite or
  general floating-point proof claim.
