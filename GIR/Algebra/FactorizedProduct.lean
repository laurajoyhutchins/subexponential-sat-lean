import GIR.Algebra.OwnershipFactorization

/-! A component plan over the canonical signed coefficient lists. The leaf
is supplied by the existing certified multiplication interface. Each low
block sums inner products, while the saturated block is recovered from one total product.
This is a reference executable plan, not the final numbered machine. -/
namespace GIR.Algebra.OwnershipQuotient

private def tabulate (c a : Nat) (t : Table c a) : List Int :=
  (List.finRange (cells c a)).map t

private theorem tabulate_length (c a : Nat) (t : Table c a) :
    (tabulate c a t).length = cells c a := by simp [tabulate]

private theorem tabulate_table (c a : Nat) (t : Table c a) :
    listTable c a (tabulate c a t) = t := by
  funext k
  simp [listTable, List.getD_eq_getElem?_getD, tabulate]

private def block (c a d : Nat) (xs : List Int) : List Int :=
  tabulate c a (slice c a (listTable c (a+1) xs) d)

private def totalBlock (c a : Nat) (xs : List Int) : List Int :=
  tabulate c a (axisTotal c a (listTable c (a+1) xs))

/-- Sum one inner product at a time. The fold retains a single running
low block, not the list of all intermediate product buffers. -/
private def addBuffer (c a : Nat) (xs ys : List Int) : List Int :=
  tabulate c a (fun k => xs.getD k.val 0 + ys.getD k.val 0)

private def lowBlock (c a d : Nat) (mul : List Int → List Int → List Int)
    (left right : List Int) : List Int :=
  (List.range (d+1)).foldl (fun acc i =>
    addBuffer c a acc (mul (block c a i left) (block c a (d-i) right)))
    (tabulate c a (fun _ => 0))

private theorem sumBuffers_table (c a n : Nat) (f : Nat → List Int) :
    listTable c a ((List.range n).foldl (fun acc i => addBuffer c a acc (f i))
      (tabulate c a (fun _ => 0))) =
      fun k => cellSum n (fun i => listTable c a (f i) k) := by
  induction n with
  | zero => simp [tabulate_table, cellSum]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold addBuffer
    rw [tabulate_table]
    funext k
    change listTable c a ((List.range n).foldl (fun acc i => addBuffer c a acc (f i))
      (tabulate c a (fun _ => 0))) k + listTable c a (f n) k = _
    rw [ih, cellSum]

private theorem lowBlock_table (c a d : Nat) (mul : List Int → List Int → List Int)
    (hm : ∀ l r, l.length = cells c a → r.length = cells c a →
      listTable c a (mul l r) = convolve c a (listTable c a l) (listTable c a r))
    (left right : List Int) :
    listTable c a (lowBlock c a d mul left right) =
      axisLowProduct c a (listTable c (a+1) left) (listTable c (a+1) right) d := by
  unfold lowBlock
  rw [sumBuffers_table]
  funext k
  unfold axisLowProduct
  apply cellSum_congr
  intro i _
  unfold block
  rw [hm _ _ (tabulate_length ..) (tabulate_length ..), tabulate_table, tabulate_table]

/-- Factor one saturating axis using any certified inner product. -/
def componentProduct (c a : Nat) (mul : List Int → List Int → List Int)
    (left right : List Int) : List Int :=
  let low := (List.range (c+1)).map fun d => lowBlock c a d mul left right
  let total := mul (totalBlock c a left) (totalBlock c a right)
  reconstructAxis c a (fun d => listTable c a (low.getD d [])) (listTable c a total)

theorem componentProduct_eq (c a : Nat) (mul : List Int → List Int → List Int)
    (hm : ∀ l r, l.length = cells c a → r.length = cells c a →
      listTable c a (mul l r) = convolve c a (listTable c a l) (listTable c a r))
    (left right : List Int) (hl : left.length = cells c (a+1)) (hr : right.length = cells c (a+1)) :
    componentProduct c a mul left right = listConvolve c (a+1) left right := by
  unfold componentProduct
  apply reconstructAxis_eq c a left right hl hr
  · intro d hd
    have hh : d < ((List.range (c+1)).map fun d => lowBlock c a d mul left right).length := by simp; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
    simp only [Option.getD_some, List.getElem_map, List.getElem_range]
    exact lowBlock_table c a d mul hm left right
  · unfold totalBlock
    rw [hm _ _ (tabulate_length ..) (tabulate_length ..), tabulate_table, tabulate_table]

/-- Factor at most `depth` axes; all leaves use the supplied product.
Depth zero is exactly the incumbent implementation. -/
def factorizedProduct (c : Nat) (leaf : Nat → List Int → List Int → List Int) :
    Nat → Nat → List Int → List Int → List Int
  | 0, a, l, r => leaf a l r
  | _+1, 0, l, r => leaf 0 l r
  | d+1, a+1, l, r => componentProduct c a (factorizedProduct c leaf d a) l r

theorem factorizedProduct_eq (c : Nat) (leaf : Nat → List Int → List Int → List Int)
    (hleaf : ∀ a l r, l.length = cells c a → r.length = cells c a →
      leaf a l r = listConvolve c a l r)
    (depth a : Nat) (left right : List Int)
    (hl : left.length = cells c a) (hr : right.length = cells c a) :
    factorizedProduct c leaf depth a left right = listConvolve c a left right := by
  induction depth generalizing a left right with
  | zero => exact hleaf a left right hl hr
  | succ depth ih =>
    cases a with
    | zero => exact hleaf 0 left right hl hr
    | succ a =>
      apply componentProduct_eq c a _ _ left right hl hr
      intro l r hL hR
      rw [ih a l r hL hR, listConvolve_correct c a l r hL hR]

/-- Number of child product calls made by the component plan: one total
and the triangular number of low-block products. -/
def componentCalls (c : Nat) : Nat :=
  1 + ((List.range (c+1)).map (·+1)).sum

/-- Structural leaf-call count of the recursive plan. It counts products,
not compiler steps, integer bit lengths, or peak live workspace. -/
def productCalls (c : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, a+1 => componentCalls c * productCalls c d a

theorem productCalls_eq (c depth a : Nat) :
    productCalls c depth a = componentCalls c ^ min depth a := by
  induction depth generalizing a with
  | zero => simp [productCalls]
  | succ d ih =>
    cases a with
    | zero => simp [productCalls]
    | succ a =>
      rw [productCalls, ih, show min (d+1) (a+1) = min d a + 1 by omega, Nat.pow_succ, Nat.mul_comm]

example : componentCalls 0 = 2 := by decide
example : componentCalls 1 = 4 := by decide
example : componentCalls 2 = 7 := by decide
example : componentCalls 3 = 11 := by decide

#print axioms componentProduct_eq
#print axioms factorizedProduct_eq
end GIR.Algebra.OwnershipQuotient
