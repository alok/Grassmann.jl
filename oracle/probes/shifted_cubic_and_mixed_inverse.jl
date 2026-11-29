# Diagnostic for Grassmann.jl 0.8.47 at 32363502c669f199e9a97ba30e4cbb340f526a4d.
using Grassmann
for roots in (monicroots, monicrootsreal, monicrootscomplex)
    out = roots(-549755805696.0, 201326591.0, -24576.0)
    println(roots, ": ", out)
    @assert all(==(8192), out)
end
V = Submanifold(S"+")
m = Multivector{V}(1.0, 2.0^-14)
u = inv(m)
println("inverse: ", value(u), "; products: ", value(m*u), ", ", value(u*m))
@assert abs(value(m*u)[2]) > 1e-4 && abs(value(u*m)[2]) > 1e-4
