import GIR.Algebra.ComponentReadout
import GIR.Algebra.Interpretation

/-! Reuse the marked algebra interface to construct directly in each
truncated component. The sparse instance is a reference specification;
packed leaves can refine it without changing the original marked traversal. -/
namespace GIR.Algebra.OwnershipQuotient

/-- Project only incoming monomials. Existing component buffers never
need to be reconstructed and projected again. -/
def projectInsert (c : Nat) (bs : List Bool) (a : MarkedAlgebra A)
    (e : Exponent) (z : Int) (p : A) : A :=
  (componentKey c bs e).elim p (fun k => a.insert k z p)

def projectAlgebra (c : Nat) (bs : List Bool) (a : MarkedAlgebra A) : MarkedAlgebra A :=
  ⟨a.zero, fun w z => projectInsert c bs a (List.replicate w 0) z a.zero,
    projectInsert c bs a, a.add, a.neg, a.mul⟩

/-- Reuse the canonical sparse insertion and pair traversal. This is the
reference semantics for a truncated component, not a new packed codec. -/
def truncatedInsert (c : Nat) (e : Exponent) (z : Int) (p : Poly) : Poly :=
  (truncateKey c e).elim p (fun k => insertTerm k z p)

def truncatedMul (c : Nat) (p q : Poly) : Poly :=
  productRows (truncatedInsert c) p q []

def truncatedAlgebra (c : Nat) : MarkedAlgebra Poly :=
  { sparseAlgebra with mul := truncatedMul c }

private theorem observe_truncatedInsert (c : Nat) (w : Exponent → Int)
    (e : Exponent) (z : Int) (p : Poly) :
    observe w (truncatedInsert c e z p) =
      z * (truncateKey c e).elim 0 w + observe w p := by
  unfold truncatedInsert
  cases truncateKey c e <;> simp [observe_insert]

theorem observe_truncatedMul (c : Nat) (w : Exponent → Int) (p q : Poly) :
    observe w (truncatedMul c p q) =
      observe (fun e => observe (truncatedPull c w e) q) p := by
  unfold truncatedMul productRows productRow productStep
  rw [observe_rows_of_insert w (fun e => (truncateKey c e).elim 0 w) (truncatedInsert c) (observe_truncatedInsert c w)]
  simp [observe, truncatedPull]

/-- The same six-operation interface applies to every component. A
component observes exactly the projected coefficients, not a polynomial
reconstructed in the original coordinates. -/
def ComponentRefines (c : Nat) (bs : List Bool) (p q : Poly) : Prop :=
  ∀ w, observe w q = componentObserve c bs w p

private theorem projectInsert_refines (c : Nat) (bs : List Bool) (e : Exponent) (z : Int)
    (p q : Poly) (h : ComponentRefines c bs p q) :
    ComponentRefines c bs (insertTerm e z p) (projectInsert c bs (truncatedAlgebra c) e z q) := by
  intro w
  unfold componentObserve
  rw [observe_insert]
  change _ = _ + componentObserve c bs w p
  rw [← h w]
  unfold projectInsert componentPull
  cases componentKey c bs e <;> simp [truncatedAlgebra, sparseAlgebra, observe_insert]

theorem component_interpretation (c : Nat) (bs : List Bool) :
    Interpretation sparseAlgebra (projectAlgebra c bs (truncatedAlgebra c)) (ComponentRefines c bs) := by
  have hz : ComponentRefines c bs [] [] := fun _ => rfl
  constructor
  · exact hz
  · intro w z
    exact projectInsert_refines c bs (List.replicate w 0) z [] [] hz
  · intro e z p q h
    exact projectInsert_refines c bs e z p q h
  · intro p q p' q' h h' w
    change observe w (add q q') = componentObserve c bs w (add p p')
    unfold componentObserve
    rw [observe_add, observe_add, h w, h' w]
    rfl
  · intro p q h w
    change observe w (neg q) = componentObserve c bs w (neg p)
    unfold componentObserve
    rw [observe_neg, observe_neg, h w]
    rfl
  · intro p q p' q' h h' w
    change observe w (truncatedMul c q q') = componentObserve c bs w (mul p p')
    rw [observe_truncatedMul, componentObserve_mul, h]
    unfold componentObserve
    apply observe_congr
    intro e
    unfold componentPull
    cases componentKey c bs e with
    | none => rfl
    | some k => exact h' (truncatedPull c w k)

/-- Lift an existing interpretation to projected insertions. This is the
only adapter required for another truncated component representation. -/
theorem projectAlgebra_related (c : Nat) (bs : List Bool)
    {a : MarkedAlgebra A} {b : MarkedAlgebra B} {R : A → B → Prop}
    (h : Interpretation a b R) : Interpretation (projectAlgebra c bs a) (projectAlgebra c bs b) R := by
  have hi (e : Exponent) (z : Int) (p : A) (q : B) (hp : R p q) :
      R (projectInsert c bs a e z p) (projectInsert c bs b e z q) := by
    unfold projectInsert
    cases componentKey c bs e with
    | none => exact hp
    | some k => exact h.insert k z p q hp
  exact ⟨h.zero, fun w z => hi (List.replicate w 0) z _ _ h.zero,
    hi, h.add, h.neg, h.mul⟩

theorem component_refines_read (c : Nat) (bs : List Bool) (p q : Poly)
    (h : ComponentRefines c bs p q) :
    observe (fun _ => 1) q = componentRead c bs p := by
  rw [componentRead_observe]
  exact h _

#print axioms component_interpretation
#print axioms projectAlgebra_related
#print axioms component_refines_read
end GIR.Algebra.OwnershipQuotient
