/-
Norms, scalar parts and inverses (AbstractTensors.jl `AT:435-480`, Grassmann.jl
`src/algebra.jl:473-555`; port-notes/grassmann-algebra.md §4.8, §4.10,
grassmann-products.md §4.13).

* `norm x` is Julia `norm(t) = norm(value(t))`: the Euclidean norm of the
  stored coefficients (metric-blind), a `Float`.
* `abs2` is Julia's: `contraction(t, t)` for homogeneous elements (a grade-0
  chain), `(~t) ⟑ t` for halves and multivectors (Julia returns its scalar part
  when that is all there is; the typed result keeps the container).
* `inv`: for a chain `~a / ⟨~a a⟩₀` (`src/algebra.jl:482-485`, valid for blades
  and versors, unchecked as in Julia); for halves and multivectors Julia's
  algorithm (`src/algebra.jl:486-532`): with `d = (~m) ⟑ m`, return `~m / d₀` when
  `d` is (numerically) a scalar, `~m ⟑ inv(d_k)` when it is a single grade `k`, and
  fail when the chosen denominator is zero or no grade qualifies (`inv?` returns
  `none`; the `Inv` instance panics with Julia's
  message). The composite functions (`exp`, `log`, ...) are a later stage.

Julia's graded `abs2`/contraction conjugate complex coefficients (`dot`); the
plan kernels use plain products (grassmann-products.md §4.12), so for complex
coefficients `abs2` here is the bilinear, not the Hermitian, square.
-/
module

public import Grassmann.Algebra.Products

@[expose] public section

namespace Grassmann

open DirectSum StaticVectors AbstractTensors JuliaBase

variable {V : TensorBundle} {G : Nat} {p : Bool} {α : Type} [Coeff α] {X : Type}

/-- Julia `norm(t) = norm(value(t))`: the Euclidean norm of the coefficients. -/
@[inline] def norm [JNorm α] [DenseLayout X V α] (x : X) : Float := (DenseLayout.values x).norm

/-- Julia `norm_sqr(value(t))`: the sum of the squared coefficient magnitudes. -/
@[inline] def normSqr [JNorm α] [DenseLayout X V α] (x : X) : Float := (DenseLayout.values x).normSqr

/-- The scalar coefficient of any element (Julia `value(scalar(t))`). -/
@[inline] def scalarValue [DenseLayout X V α] (x : X) : α := getD (gradePart x 0).v 0

/-- Julia `isapprox(a, b; atol, rtol)` of two elements of the same space
(`AbstractTensors.jl:229-232`, and `src/multivectors.jl:1103-1105` for
multivectors and halves): finite norms and
`norm(a - b) ≤ max(atol, rtol·max(norm a, norm b))` on the dense coefficients,
with `rtol = rtoldefault(α)` (`√eps` for floats, `0` for exact types) unless
`atol > 0`. Chains of one grade compare componentwise instead (`Chain.isapprox`). -/
def isapprox {Y : Type} [JNorm α] [JApprox α] [DenseLayout X V α] [DenseLayout Y V α] (a : X) (b : Y)
    (atol : Float := 0) (rtol : Float := if atol > 0 then 0 else JApprox.rtolDefault (α := α)) : Bool :=
  let x := toMultivector a
  let y := toMultivector b
  let nx := x.v.norm
  let ny := y.v.norm
  nx.isFinite && ny.isFinite && (x - y).v.norm ≤ F64.max atol (rtol * F64.max nx ny)

variable [Kernels V]

namespace Chain

/-- Julia `abs2(t) = contraction(t, t)` for a chain: the grade-0 chain `⟨~t t⟩₀`. -/
@[inline] def abs2 (c : Chain V G α) : Chain V 0 α :=
  (contraction c c : Chain V (G - G) α).cast (Nat.sub_self G)

/-- Julia `inv(t) = ~t / value(scalar(abs2(t)))` (`src/algebra.jl:482-485`). -/
@[inline] def inv [Div α] (c : Chain V G α) : Chain V G α := c.reverse / getD c.abs2.v 0

instance [Div α] : Inv (Chain V G α) := ⟨Chain.inv⟩

end Chain

namespace Single

/-- Julia `abs2(t) = contraction(t, t)` for a single term: a scalar. -/
def abs2 {G : Nat} (s : Single V G α) : α :=
  scaleBy ((V.terms₂ .contraction s.bits s.bits).toOption.bind
    (fun ts => (ts.find? (·.bits == 0)).map (·.coef)) |>.getD 0) (s.val * s.val)

/-- Julia `inv(t)` for a single term: `~t / abs2(t)` (`src/algebra.jl:536-546`). -/
@[inline] def inv [Div α] {G : Nat} (s : Single V G α) : Single V G α := (~s) / s.abs2

instance [Div α] {G : Nat} : Inv (Single V G α) := ⟨Single.inv⟩

end Single

/-- Scalar part candidate for the inverse: compare the off-scalar
coefficients themselves, not the difference of two almost equal norms. -/
@[inline] def scalarInverseCandidate {n : Nat} [JNorm α] (v : Values α n) (a : α) : Bool :=
  let scale := JNorm.norm a
  let off := Float.sqrt (v.foldlIdx (fun sum i x =>
    if i.val == 0 then sum else sum + JNorm.abs2 x) 0)
  scale.isFinite && off.isFinite && off ≤ F64.rtoldefault * scale

/-- Return the only nonzero coefficient when its squared magnitude underflows or
overflows. Restrict normalization to one coefficient so it cannot erase a
smaller term in a mixed multivector. -/
def singleExtremeScale {n : Nat} [JNorm α] (v : Values α n) : Option α :=
  let (count, candidate) := v.foldlIdx (fun (count, candidate) _ x =>
    if Coeff.isZero x then (count, candidate) else (count + 1, x)) ((0 : Nat), (Coeff.zero : α))
  let q := JNorm.abs2 candidate
  let a := JNorm.norm candidate
  if count == 1 && a != 0 && a.isFinite && (q == 0 || !q.isFinite) then some candidate
  else none

/-- Require an exactly scalar normalized reverse product. A truly null blade
still has no inverse at unit scale. -/
def exactNonzeroScalar {n : Nat} [JNorm α] (v : Values α n) (a : α) : Bool :=
  !Coeff.isZero a && (JNorm.norm a).isFinite &&
    v.foldlIdx (fun ok i x => ok && (i.val == 0 || Coeff.isZero x)) true

namespace Half

/-- Julia `abs2(t) = (~t) ⟑ t` for a half: a spinor. -/
@[inline] def abs2 (h : Half V p α) : Half V false α := ((~h) * h : Half V (p ^^ p) α).cast (by simp)

/-- Julia `inv(m)` for a spinor or co-spinor (`src/algebra.jl:486-532`), or
`none` when the selected denominator is zero or Julia rejects the grade. -/
def inv? [Div α] [JNorm α] (h : Half V p α) : Option (Half V p α) :=
  let rm := ~h
  let d := h.abs2
  let d0 := getD d.v 0
  let scaled := if Coeff.isZero d0 || !(JNorm.norm d0).isFinite then
    (singleExtremeScale h.v).bind fun x =>
      let u := h / x
      let d' := u.abs2
      let a := getD d'.v 0
      if exactNonzeroScalar d'.v a then
        let r := ((~u) / a) / x
        if r.v.foldlIdx (fun ok _ c => ok && (JNorm.norm c).isFinite) true &&
            !r.v.foldlIdx (fun zero _ c => zero && Coeff.isZero c) true then some r else none
      else none
  else none
  if scaled.isSome then scaled
  else if scalarInverseCandidate d.v d0 then
    if Coeff.isZero d0 then none else some (rm / d0)
  else
    let fd := d.v.norm
    (List.range (V.n + 1)).findSome? fun k =>
      if k == 0 || k % 2 == 1 then none else
      let dk := d.grade k
      if F64.isapprox dk.v.norm fd && !Coeff.isZero (getD dk.abs2.v 0) then
        some ⟨Kernels.binProj .mul (halfLayout p) (.chain k) (halfLayout p) rm.v dk.inv.v⟩
      else none

instance [Div α] [JNorm α] : Inv (Half V p α) :=
  ⟨fun h => match h.inv? with
    | some x => x
    | none => panic! "inv(m) is undefined (Grassmann.jl src/algebra.jl:486-532)"⟩

end Half

namespace Multivector

/-- Julia `abs2(t) = (~t) ⟑ t` for a multivector. -/
@[inline] def abs2 (m : Multivector V α) : Multivector V α := (~m) * m

/-- Julia `inv(m)` for a multivector (`src/algebra.jl:486-532`), or `none` where
the selected denominator is zero or Julia rejects the grade. -/
def inv? [Div α] [JNorm α] (m : Multivector V α) : Option (Multivector V α) :=
  let rm := ~m
  let d := rm * m
  let d0 := d.scalarValue
  let scaled := if Coeff.isZero d0 || !(JNorm.norm d0).isFinite then
    (singleExtremeScale m.v).bind fun x =>
      let u := m / x
      let d' := (~u) * u
      let a := d'.scalarValue
      if exactNonzeroScalar d'.v a then
        let r := ((~u) / a) / x
        if r.v.foldlIdx (fun ok _ c => ok && (JNorm.norm c).isFinite) true &&
            !r.v.foldlIdx (fun zero _ c => zero && Coeff.isZero c) true then some r else none
      else none
  else none
  if scaled.isSome then scaled
  else if scalarInverseCandidate d.v d0 then
    if Coeff.isZero d.scalarValue then none else some (rm / d.scalarValue)
  else
    let fd := d.v.norm
    (List.range (V.n + 1)).findSome? fun k =>
      if k == 0 then none else
      let dk := d.grade k
      if F64.isapprox dk.v.norm fd && !Coeff.isZero (getD dk.abs2.v 0) then
        some ⟨Kernels.bin .mul .full (.chain k) .full rm.v dk.inv.v⟩
      else none

instance [Div α] [JNorm α] : Inv (Multivector V α) :=
  ⟨fun m => match m.inv? with
    | some x => x
    | none => panic! "inv(m) is undefined (Grassmann.jl src/algebra.jl:486-532)"⟩

end Multivector

namespace Couple

/-- The scalar `e_B e_B` of a couple's blade (a blade squares to a scalar in every metric). -/
def bladeSquare (V : TensorBundle) (b : UInt64) : Rat :=
  (V.terms₂ .mul b b).toOption.bind (fun ts => (ts.find? fun (t : BladeTerm) => t.bits == 0 && t.z == 0).map (·.coef)) |>.getD 0

/-- `inv(re + im·B) = (re - im·B) / (re² - im²·B²)`, the inverse for every blade
`B` (Julia's `inv(::Couple)` assumes `B² < 0` and is wrong otherwise: defect
`couple-inv-hyperbolic`, fixed here). A degenerate couple (`B = 0`) is the
scalar `re + im`. -/
def inv [Div α] (z : Couple V α) : Couple V α :=
  if z.bits == 0 then ⟨0, Coeff.one / (z.re + z.im), Coeff.zero⟩
  else
    let den := z.re * z.re - scaleBy (bladeSquare V z.bits) (z.im * z.im)
    ⟨z.bits, z.re / den, -z.im / den⟩

instance [Div α] : Inv (Couple V α) := ⟨Couple.inv⟩

/-- Julia `abs2(z) = re² + im²·abs2(e_B)` for a couple (`src/multivectors.jl:669`):
the scalar part of `(~z) ⟑ z` (`abs2(e_B) = ⟨~e_B e_B⟩₀ = contraction(e_B, e_B)`). -/
def abs2 (z : Couple V α) : α :=
  if z.bits == 0 then (z.re + z.im) * (z.re + z.im)
  else
    let f := (V.terms₂ .contraction z.bits z.bits).toOption.bind
      (fun ts => (ts.find? fun (t : BladeTerm) => t.bits == 0 && t.z == 0).map (·.coef)) |>.getD 0
    z.re * z.re + scaleBy f (z.im * z.im)

end Couple

namespace PseudoCouple

/-- Julia `abs2(z)` for a pseudo-couple (`src/multivectors.jl:689-696`): the full
`(~z) ⟑ z`, which need not be a scalar (`abs2(v₁₂ + 2v₁₂₃) = 5 + 4v₃` in `ℝ3`). -/
@[inline] def abs2 (z : PseudoCouple V α) : Multivector V α := (~(toMultivector z)) * toMultivector z

end PseudoCouple

/-- Julia `a / b = a ⟑ inv(b)` (**right** division, `AbstractTensors.jl:320`)
between elements. -/
instance (priority := low) {Y Z : Type} [DenseLayout X V α] [DenseLayout Y V α] [Inv Y]
    [HMul X Y Z] : HDiv X Y Z := ⟨fun a b => a * b⁻¹⟩

/-- Right division by an element without a typed inverse (`PseudoCouple`):
through the `Multivector` inverse (Julia's algorithm; panics where it is undefined). -/
instance (priority := 50) {Y : Type} [DenseLayout X V α] [DenseLayout Y V α] [Div α] [JNorm α] :
    HDiv X Y (Multivector V α) := ⟨fun a b => toMultivector a * (toMultivector b)⁻¹⟩

end Grassmann
