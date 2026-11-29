# Diagnostic for the inherited behavior, not a correctness oracle.
using Grassmann

for roots in (monicroots, monicrootsreal, monicrootscomplex)
    out = roots(0.0, 0.0)
    println(roots, " for z²: ", out)
    @assert iszero(out[1]) && isnan(out[2])
end
bad = monicrootsreal(1.0, 0.0, 0.0)
println("z³+1, real-only: ", bad, "; general: ", monicroots(1.0, 0.0, 0.0))
@assert all(iszero, bad)
@assert all(z -> z*z*z + 1 == 1, bad)  # every reported zero has residual 1

V = Submanifold(S"+-")
n = Multivector{V}(0.0, 1.0, 1.0, 0.0)
println("n²: ", n*n, "; inv(n): ", inv(n))
@assert all(iszero, value(n*n))
@assert any(!isfinite, value(inv(n)))
