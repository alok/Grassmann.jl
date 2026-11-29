# Run against upstream Grassmann v0.8.47 (32363502c669f199e9a97ba30e4cbb340f526a4d).
using Grassmann
a = Submanifold(S"+-+")
for (x, atol) in ((1.0, 0.0), (0.5, 2e-9), (2.0^-40, 1e-8))
    for b in (Multivector{a}(x,0.,0.,0.,0.,0.,0.,0.), Spinor{a}(x,0.,0.,0.))
        actual = value(scalar(log(b)))
        reference = log(x)
        println((type=typeof(b), x=x, actual=actual, reference=reference))
        expected = x == 2.0^-40 ? -10.480503180916056 : reference
        @assert isapprox(actual, expected; atol=atol, rtol=0)
        if x == 2.0^-40
            @assert abs(actual - reference) > 17
        end
    end
end
