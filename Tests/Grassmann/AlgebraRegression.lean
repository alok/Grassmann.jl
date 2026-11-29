import Grassmann.Composite.Metric
import Grassmann.Forms.Roots

open Grassmann DirectSum StaticVectors Grassmann.Forms Grassmann.Metric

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

/-- A triple copy of a true root does not reconstruct the original polynomial. -/
theorem cubicVietaWitness :
    (8191 : Int)*8192 + 8191*8193 + 8192*8193 = 201326591 ∧
    3*(8192 : Int)^2 ≠ 201326591 := by decide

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

set_option maxHeartbeats 400000 in
private def logarithmChecks : Array (Bool × String) :=
  let pureLogs : List (Float × Float) :=
    [(1, 0), (0.5, -0.6931471805599453), (9.094947017729282e-13, -27.725887222397812),
      (1099511627776, 27.725887222397812)]
  let pureLogChecks := pureLogs.toArray.map fun (x, expected) =>
    let a : Multivector (S!"+-+") Float := Multivector.ofFn fun i => if i.val == 0 then x else 0
    let close := fun (values : List Float) =>
      match values with
      | y :: ys => (y-expected).abs < 1e-12 && ys.all (· == 0)
      | [] => false
    (close a.log.v.toList && ((a.half false).logSeries?.map (fun s => close s.v.toList)).getD false,
      s!"pure logarithm agrees with scalar reference at log(x) = {expected}")
  let logMixed : Multivector (S!"++") Float := Multivector.ofList [1,0,0,0.00000001]
  let mixedLog := logMixed.log
  let mixedSpinLog : Option (Half (S!"++") false Float) := (logMixed.half false).logSeries?
  let logMinusOne : Multivector (S!"++") Float := Multivector.ofList [-1,0,0,0]
  let keepsSpinBivector : Bool :=
    match mixedSpinLog with
    | some spin =>
      match spin.v.toList with
      | [_, b] => decide ((b - (1e-8 : Float)).abs < (1e-15 : Float))
      | _ => false
    | none => false
  pureLogChecks ++ #[
    ((mixedLog.coeff 3 - 1e-8).abs < 1e-15 && keepsSpinBivector,
      "logarithm retains tiny nonzero bivector at x near one"),
    (logMinusOne.log?.isNone && (logMinusOne.half false).logSeries?.isNone,
      "logarithm keeps generic inverse failure at minus one")]


private def powTwo (e : Int) : Float :=
  (List.range e.natAbs).foldl (fun x _ => if e < 0 then x / 2 else x * 2) 1

private def scalingChecks : Array (Bool × String) := Id.run do
  let mut checks := #[]
  let identity : List Float := [1,0,0,0]
  for exponent in ([-600, 0, 600] : List Int) do
    let s := powTwo exponent
    for k in [1,2,3] do
      let m : Multivector (S!"+-") Float := Multivector.ofFn fun i =>
        if i.val == k then s else 0
      let want : Multivector (S!"+-") Float := Multivector.ofFn fun i =>
        if i.val == k then (if k == 2 then -1 else 1) / s else 0
      let good := fun (u : Multivector (S!"+-") Float) =>
        u.v.toList == want.v.toList && (m*u).v.toList == identity && (u*m).v.toList == identity
      checks := checks.push (((m.inv?.map good).getD false &&
        (m.invFast?.map good).getD false), s!"dense inverse of scaled blade {k} at 2^{exponent}")
      if k == 3 then
        let spin := m.half false
        let goodSpin := fun (u : Half (S!"+-") false Float) => good u.toMV
        checks := checks.push (((spin.inv?.map goodSpin).getD false &&
          (spin.invFast?.map goodSpin).getD false), s!"spinor inverse at 2^{exponent}")
  let barelyNonzero : Multivector (S!"+-") Float :=
    Multivector.ofList [0, Float.ofBits 1, 0, 0]
  let tinyNull : Multivector (S!"+-") Float :=
    Multivector.ofList [0, powTwo (-600), powTwo (-600), 0]
  checks := checks.push ((barelyNonzero.inv?.isNone && barelyNonzero.invFast?.isNone),
    "still rejects a blade whose formal reciprocal does not fit in Float64")
  checks := checks.push ((tinyNull.inv?.isNone && tinyNull.invFast?.isNone),
    "scaled null vector still has no successful inverse")
  let y := powTwo 511
  for (a, b, expected) in [(powTwo 1000, -(powTwo 520 + powTwo 480), [powTwo 480,powTwo 520]),
      (-powTwo 1022, 0, [-y,y]), (powTwo 1022, -powTwo 512, [y,y]), (6, -5, [2,3])] do
    let v := values #[a,b]
    let realGeneral := match Roots.monicroots? v with
      | some (.real r) => r.toList == expected
      | _ => false
    let realComplex := match Roots.monicrootscomplex? v with
      | some r => (r.toList.map (·.re)) == expected && r.toList.all (fun z => z.im == 0)
      | _ => false
    checks := checks.push ((realGeneral && allReal v (fun r => r.toList == expected) &&
      realComplex), "scaled quadratic exact real roots across all three APIs")
  let v := values #[powTwo 1022,0]
  let imagGood := fun (r : Values (JuliaBase.Complex Float) 2) =>
    r.toList.map (·.im) == [-y,y] && r.toList.all (fun z => z.re == 0)
  let imagGeneral := match Roots.monicroots? v with
    | some (.complex r) => imagGood r
    | _ => false
  return checks.push ((imagGeneral && rejects v &&
    ((Roots.monicrootscomplex? v).map imagGood).getD false),
    "scaled quadratic keeps both conjugates and rejects real-only call")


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
  let shifted := values #[-549755805696,201326591,-24576]
  let shiftedTriple := values #[-549755813888,201326592,-24576]
  let wanted : List Float := [8191,8192,8193]
  let closeRoots := fun (v : Values Float 3) =>
    (v.toList.zip wanted).all fun (x,y) => (x-y).abs < 1e-10
  let generalShift := match Roots.monicroots? shifted with
    | some (.real v) => closeRoots v
    | _ => false
  let complexShift := match Roots.monicrootscomplex? shifted with
    | some v => closeRoots (v.map (·.re)) && v.toList.all (fun z => z.im.abs < 1e-10)
    | _ => false
  let m : Multivector (S!"+") Float := Multivector.ofList [1,0.00006103515625]
  let m4 : Multivector (S!"++++") Float := Multivector.ofFn fun i =>
    if i.val == 0 then 1 else if i.val == 15 then 0.00006103515625 else 0
  let spinMixed := m4.half false
  let unitResidual := fun (v : Multivector (S!"+") Float) =>
    ((v.coeff 0)-1).abs < 1e-12 && (v.coeff 1).abs < 1e-12
  let hasGoodSolve := match invMetricLinear? (Gram.ofSpace (S!"+")) m with
    | none => false
    | some v => unitResidual (m*v) && unitResidual (v*m)
  return logarithmChecks ++ scalingChecks ++ #[
    (generalShift, "translated cubic keeps three distinct roots (general)"),
    (allReal shifted closeRoots, "translated cubic keeps three distinct roots (real)"),
    (complexShift, "translated cubic keeps three distinct roots (complex)"),
    (allReal shiftedTriple (fun v => v.toList == [8192,8192,8192]), "true shifted triple root"),
    (m.inv?.isNone && m.invFast?.isNone, "dense shortcut refuses mixed-grade reverse product"),
    (spinMixed.inv?.isNone && spinMixed.invFast?.isNone, "spinor shortcut refuses mixed-grade reverse product"),
    (hasGoodSolve, "general solver still finds a two-sided inverse for the mixed element"),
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
