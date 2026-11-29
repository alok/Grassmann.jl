import Init

namespace GrassmannTests.ExpProjectorSpec

/- Independent small signature-Clifford model. Basis blade masks use low-bit-first
   coordinates, and neg encodes which e_i square to -1. Coefficients are integers. -/
def bladeSign (n neg a b : Nat) : Int :=
  let crossings := (List.range n).foldl (fun s i =>
    if a.testBit i then s + ((List.range i).filter (fun j => b.testBit j)).length else s) 0
  let negSquares := ((List.range n).filter
    (fun i => a.testBit i && b.testBit i && neg.testBit i)).length
  if (crossings + negSquares) % 2 = 0 then 1 else -1

def squareCoeff (n neg : Nat) (masks : List Nat) (k : Nat) : Int :=
  masks.foldl (fun s a =>
    masks.foldl (fun t b => if a ^^^ b = k then t + bladeSign n neg a b else t) s) 0

def squareWitness (n neg : Nat) (masks : List Nat) : Bool :=
  (List.range (2^n)).all fun k =>
    squareCoeff n neg masks k == (if masks.contains k then (masks.length : Int) else 0)

/-- The unnormalized idempotent sum in the 3D test satisfies S² = 4S. -/
theorem square3 : squareWitness 3 2 [0,1,6,7] = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The 5D test sum satisfies S² = 8S. -/
theorem square5 : squareWitness 5 10 [0,1,6,7,24,25,30,31] = true := by decide


/-- The even spinor sum in 4D satisfies S² = 4S. -/
theorem squareSpinor4 : squareWitness 4 10 [0,3,12,15] = true := by decide

end GrassmannTests.ExpProjectorSpec
