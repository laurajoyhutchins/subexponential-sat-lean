import GIR.Algebra.OwnershipFactorization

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

end GIRTests.OwnershipFactorization
