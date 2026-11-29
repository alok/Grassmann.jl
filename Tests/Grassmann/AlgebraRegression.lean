import Grassmann.Composite.Dense
import Grassmann.Forms.Roots

open Grassmann DirectSum StaticVectors Grassmann.Forms

namespace GrassmannTests.AlgebraRegression

/-- In a unital algebra, a nonzero square-zero element cannot have a right inverse.
The algebraic laws are explicit hypotheses; this is not a statement about IEEE arithmetic. -/
theorem noRightInverseOfSquareZero {A : Type} [Mul A] [OfNat A 0] [OfNat A 1]
    (assoc : ∀ a b c : A, (a * b) * c = a * (b * c))
    (zeroMul : ∀ a : A, 0 * a = 0) (mulOne : ∀ a : A, a * 1 = a)
    {n u : A} (nn : n * n = 0) (nz : n ≠ 0) (rightInv : n * u = 1) : False := by
  apply nz
  calc
    n = n * 1 := (mulOne n).symm
    _ = n * (n * u) := congrArg (n * ·) rightInv.symm
    _ = (n * n) * u := (assoc n n u).symm
    _ = 0 := by rw [nn, zeroMul]

private def values (a : Array Float) : Values Float a.size :=
  Values.ofFn fun i => a[i]

private def allReal {n : Nat} (a : Values Float n) (p : Values Float n → Bool) : Bool :=
  match Roots.monicrootsreal? a with
  | some (.ok r) => p r
  | _ => false

private def rejects {n : Nat} (a : Values Float n) : Bool :=
  match Roots.monicrootsreal? a with
  | some (.error _) => true
  | _ => false

def checks : Array (Bool × String) := Id.run do
  let zeros := values #[0,0]
  let realZero := match Roots.monicroots? zeros with
    | some (.real r) => r.toList == [0,0]
    | _ => false
  let complexZero := match Roots.monicrootscomplex? zeros with
    | some r => r.toList.all (fun z => z.re == 0 && z.im == 0)
    | _ => false
  let n : Multivector (S!"+-") Float := Multivector.ofList [0,1,1,0]
  let zn : Multivector (S!"+-") Float := Multivector.zero
  let u : Multivector (S!"+-") Float := Multivector.ofList [0,0,2,0]
  let spinZeroDiv := (Multivector.ofList [1,0,0,1] : Multivector (S!"+-") Float).half false
  let spinUnit := (Multivector.ofList [0,0,0,2] : Multivector (S!"+-") Float).half false
  return #[
    (realZero, "general z² has two real zero roots"),
    (allReal zeros (fun r => r.toList == [0,0]), "real z² has two zero roots"),
    (complexZero, "complex z² has two finite zero roots"),
    (allReal (values #[0,2]) (fun r => r.toList == [-2,0]), "z(z+2) keeps root order"),
    (allReal (values #[0,-2]) (fun r => r.toList == [0,2]), "z(z-2) keeps root order"),
    (rejects (values #[1,0,0]), "real-only z³+1 cannot return three real roots"),
    (rejects (values #[-1,0,0]), "real-only z³-1 cannot return three real roots"),
    (allReal (values #[0,0,0]) (fun r => r.toList == [0,0,0]), "z³ is a real triple root"),
    (allReal (values #[-1,3,-3]) (fun r => r.toList == [1,1,1]), "(z-1)³ is a real triple root"),
    ((n*n).isZero && !n.isZero, "nonzero null vector squares to zero"),
    (n.inv?.isNone && n.invFast?.isNone, "null multivector has no successful inverse"),
    (zn.inv?.isNone && zn.invFast?.isNone, "zero multivector has no successful inverse"),
    (spinZeroDiv.inv?.isNone && spinZeroDiv.invFast?.isNone, "spinor zero divisor has no successful inverse"),
    ((u.invFast?.map fun v => (u*v).v.toList == [1,0,0,0]).getD false,
      "mixed-signature invertible vector still inverts"),
    ((spinUnit.invFast?.map fun v => (spinUnit.toMV*v.toMV).v.toList == [1,0,0,0]).getD false,
      "invertible spinor still inverts")]

end GrassmannTests.AlgebraRegression
