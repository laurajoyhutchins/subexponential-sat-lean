import GIR.Algebra.FactorizedProduct
import GIR.Algebra.MixedGuardLayout

/-! Signed regression of the component interface, including the zero cap
and more than one saturating axis. These are finite tests, not performance
measurements of a packed backend. -/
namespace GIRTests.OwnershipFactorization
open GIR.Algebra.OwnershipQuotient

private def check (c a : Nat) (left right : List Int) : Bool :=
  let p := listTable c (a+1) left
  let q := listTable c (a+1) right
  reconstructAxis c a (axisLowProduct c a p q)
    (convolve c a (axisTotal c a p) (axisTotal c a q)) == listConvolve c (a+1) left right

example : check 0 0 [-2,3] [5,-7] = true := by decide
example : check 1 0 [1,-2,3,0,-4,2] [-3,4,1,-1,2,0] = true := by decide
example : check 0 2 [-1,2,-3,4,5,0,-2,1] [3,-2,1,0,2,-3,4,5] = true := by decide

-- The compact low-axis radix must reject overflow without carrying it
-- into another axis. The zero-cap radix-one case is also supported.
example : MixedGuard.route 2 [false,true]
    (MixedGuard.rank 2 [false,true] [3,1,1] + MixedGuard.rank 2 [false,true] [2,1,1]) =
    some (MixedGuard.rank 2 [false,true] [3,2,2]) := by decide
example : MixedGuard.route 2 [false,true]
    (MixedGuard.rank 2 [false,true] [3,2,1] + MixedGuard.rank 2 [false,true] [2,1,1]) = none := by decide
example : MixedGuard.route 0 [true,false] 2 = some 1 := by decide
example : MixedGuard.leafVolume 3 4 4 0 = 16384 := by decide
example : MixedGuard.peakLeaf 3 4 4 0 = 9604 := by decide

private def signedDigits (n seed : Nat) : List Int :=
  (List.range n).map fun i => Int.ofNat (((i*7919+seed*104729)%65537)%17)-8

def run : IO Unit := do
  let mut cases := 0
  for c in List.range 4 do
    for a in List.range 3 do
      let n := cells c (a+1)
      if n ≤ 100 then
        for seed in List.range 12 do
          let left := signedDigits n seed
          let right := signedDigits n (seed+17)
          unless check c a left right do
            throw (IO.userError s!"ownership factorization mismatch: {c}, {a+1}, {seed}")
          cases := cases+1
  IO.println s!"ownership factorization: {cases} signed list comparisons"

#eval run

/-- Exercise each admissible depth and one depth beyond the axis count.
The same cases are used for the incumbent and packed-leaf plans. -/
def runProduct (name : String) (product : Nat → Nat → Nat → List Int → List Int → List Int) : IO Unit := do
  let mut cases := 0
  for c in List.range 4 do
    for a in List.range 4 do
      let n := cells c a
      if n ≤ 100 then
        for seed in List.range 12 do
          let left := signedDigits n seed
          let right := signedDigits n (seed+17)
          let expected := listConvolve c a left right
          for depth in List.range (a+2) do
            unless product c depth a left right == expected do
              throw (IO.userError s!"{name} mismatch: {c}, {a}, {depth}, {seed}")
            cases := cases+1
  IO.println s!"{name}: {cases} signed list comparisons"

#eval runProduct "recursive factorization" (fun c => factorizedProduct c (listConvolve c))

end GIRTests.OwnershipFactorization
