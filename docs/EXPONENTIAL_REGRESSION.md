# Dense exponential regression: an inherited Julia stopping rule

In signature `+-+`, take the commuting involutions x=e₁ and y=e₂₃.
With S=1+x+y+xy, S²=4S, so P=S/4 is idempotent.
Set b=S/2=2P. Then exp(b)=1+(exp(2)-1)P. The scalar coefficient
is 2.5972640247326626, not 1.5. Also exp(b)exp(−b)=1, not an element
with scalar coefficient 0. The old loop initialized its accumulator to b
and refused to add b²/2, which has the same coefficient norm, exactly 1.

A strict-growth case rules out fixing this with a non-strict comparison. In
signature `+-+-+`, use x=e₁, y=e₂₃, z=e₄₅, S=(1+x)(1+y)(1+z) and b=9S/32.
Here S²=8S. The second term is larger than the first (norms 0.894932 and
0.795495) but below 1, so the old rule again drops it. The scalar coefficient
was 1.28125 instead of 2.0609669795448156. A third regression uses the even
spinor containing the four masks 0, 3, 12, 15 in signature `+-+-`.

The exact mask multiplication checks in
[`ExpProjectorSpec.lean`](../Tests/Grassmann/ExpProjectorSpec.lean) are
kernel-checked in an independent finite integer model. The Float64 tests
compare every coefficient of the actual implementation against the closed
form (and the dense inverse identity). They are executable regressions,
not proofs of Float64 accuracy on arbitrary inputs.

```sh
lake build --wfail Tests.Grassmann.ExpRegression
lake env lean --run Tests/Grassmann/ExpRegressionMain.lean
julia --startup-file=no --project=oracle oracle/probes/exp_premature_stop.jl
```

Julia's [generated loop](https://github.com/chakravala/Grassmann.jl/blob/32363502c669f199e9a97ba30e4cbb340f526a4d/src/composite.jl#L54-L95)
has the corresponding guard. The Julia probe asserts the **old**, defective
outcome so it can diagnose the pinned upstream, not enforce that behavior if
upstream fixes it. The port now scales finite dense multivector/Spinor
`expm1` inputs, stops on small terms rather than monotonicity, and undoes
scaling in `expm1` form. Closed-form dispatch is unchanged. This change does
not replace the legacy `cosh`, `sinh`, `qlog`, or generic small-carrier loops.
