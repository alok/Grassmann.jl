using Grassmann
using LinearAlgebra

function report(label, b, t, n)
    b2 = b*b
    y = exp(b)
    actual = value(scalar(y))
    expected = 1 + expm1(n*t)/n
    closure = value(scalar(y*exp(-b)))
    println(label, ": norm=", norm(b), ", secondTerm=", norm(b2/2),
            ", exp scalar=", actual, ", expected=", expected,
            ", exp(b)exp(-b) scalar=", closure)
    @assert isapprox(actual, 1+t; rtol=0, atol=1e-12)
    @assert abs(actual-expected)>0.4
end

a = Submanifold(S"+-+")
report("equal norms", Multivector{a}(0.5,0.5,0.,0.,0.,0.,0.5,0.5), 0.5, 4)

b = Submanifold(S"+-+-+")
report("strictly growing term", Multivector{b}(ntuple(i -> i in (1, 2, 11, 16, 17, 22, 31, 32) ? 0.28125 : 0.0, 32)...), 0.28125, 8)

c = Submanifold(S"+-+-")
report("even spinor equal norms", Spinor{c}(0.5, 0.5, 0., 0., 0., 0., 0.5, 0.5), 0.5, 4)
