import Tests.Grassmann.ExpProjectorSpec
import Grassmann.Composite.Metric

open Grassmann DirectSum Grassmann.Metric

namespace GrassmannTests.ExpRegression

private def sample (V : TensorBundle) (masks : Array UInt64) (t : Float) : Multivector V Float :=
  Multivector.ofFn fun i =>
    if masks.contains ((Leibniz.indexBasisAll V.n).getD i.val 0) then t else 0

/-- If S is a sum of m commuting involution products, S²=mS. Therefore
exp(tS)=1+(exp(mt)-1)S/m, an oracle independent of either GA implementation. -/
private def dense (checks : Array (Bool × String)) (label : String) (V : TensorBundle) [Kernels V]
    (masks : Array UInt64) (t : Float) : Array (Bool × String) := Id.run do
  let b := sample V masks t
  let m := masks.size.toFloat
  let c := (Float.exp (m*t) - 1) / m
  let y := b.exp
  let u := b.expm1
  let z := y * (b.map (- ·)).exp
  let mut checks := checks
  for (mask, actual) in y.terms do
    let scalar : Float := if mask == 0 then 1 else 0
    let coef : Float := if masks.contains mask then c else 0
    checks := checks.push (((actual - (scalar+coef)).abs < 1e-10), s!"{label}: exp coefficient at mask {mask}, got {actual}, expected {scalar+coef}")
    checks := checks.push (((u.coeff mask - coef).abs < 1e-10), s!"{label}: expm1 coefficient at mask {mask}")
    checks := checks.push (((z.coeff mask - scalar).abs < 1e-10), s!"{label}: exp(b)*exp(-b) at mask {mask}")
  return checks

/-- Equality and strict growth at the second term each used to discard it, for
both dense multivectors and even spinors (use disjoint mixed-sign bivectors). -/
def checks : Array (Bool × String) := Id.run do
  let checks := dense #[] "equal first two term norms" S!"+-+" #[0, 1, 6, 7] 0.5
  let checks := dense checks "growing second term below one" S!"+-+-+" #[0, 1, 6, 7, 24, 25, 30, 31] 0.28125
  let v := sample S!"+-+-" #[0, 3, 12, 15] 0.5
  let s := v.half false
  let want := (Float.exp 2 - 1) / 4
  let mut checks := checks
  for (mask, actual) in s.exp.toMV.terms do
    let scalar : Float := if mask == 0 then 1 else 0
    let coef : Float := if (#[0,3,12,15] : Array UInt64).contains mask then want else 0
    checks := checks.push (((actual - (scalar+coef)).abs < 1e-10), s!"spinor exp at mask {mask}")
    checks := checks.push (((s.expm1.toMV.coeff mask - coef).abs < 1e-10), s!"spinor expm1 at mask {mask}")
  return checks

end GrassmannTests.ExpRegression
