# Diagnostic of the inherited Grassmann.jl 0.8.47 behavior.
using Grassmann
println("Julia ", VERSION, " Grassmann ", Base.pkgversion(Grassmann),
        " DirectSum ", Base.pkgversion(Grassmann.DirectSum))
V = Submanifold(S"+-")
for e in (-600,0,600), k in (2,3,4)
    s = exp2(Float64(e))
    m = Multivector{V}(ntuple(i -> i == k ? s : 0.0, 4)...)
    v = Multivector{V}(ntuple(i -> i == k ? (k == 3 ? -1 : 1)/s : 0.0, 4)...)
    @assert collect(value(m*v)) == collect(value(v*m)) == [1.0,0.0,0.0,0.0]
    inherited = inv(m)
    println("inverse ", e, " ", k-1, ": ", inherited)
    if e < 0
        @assert any(!isfinite, value(inherited))
    elseif e > 0
        @assert iszero(inherited)
    else
        @assert collect(value(inherited)) == collect(value(v))
    end
    if k == 4
        spin = inv(Spinor{V}(0.0,s))
        println("spin ", e, ": ", spin)
        if e < 0
            @assert any(!isfinite, value(spin))
        elseif e > 0
            @assert iszero(spin)
        else
            @assert collect(value(spin)) == [0.0,1.0]
        end
    end
end
p(e) = exp2(Float64(e))
for (a,b) in ((p(1000),-(p(520)+p(480))),(-p(1022),0.0),(p(1022),-p(512)),(p(1022),0.0))
    for f in (monicroots,monicrootsreal,monicrootscomplex)
        got = try
            f(a,b)
        catch err
            @assert f === monicrootsreal && a == p(1022) && b == 0 && err isa DomainError
            println(f, " DomainError (expected for the non-real case)")
            continue
        end
        println(f, " ", got)
        @assert any(!isfinite, got)
    end
end
@assert monicroots(6.0,-5.0) == [2.0,3.0]
