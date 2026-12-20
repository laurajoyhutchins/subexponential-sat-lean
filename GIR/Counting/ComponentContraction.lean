import GIR.Algebra.ComponentFamily
import GIR.Counting.PolynomialInterpretation

/-! Independent component contraction without inverse transforms. The
original scheme, retrieval checks and marked expression are unchanged.
The generic leaf refinement is the boundary for a future packed backend. -/
namespace GIR.Counting
open GIR.Algebra GIR.Algebra.OwnershipQuotient GIR.Scheme GIR.RobustRetrieval

/-- Stream components one at a time. A backend may instead share the
non-algebraic work across all components via pointwise operations. -/
def componentContractWith (c : Nat) (a : List Bool → MarkedAlgebra A)
    (readout : List Bool → A → Int) (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) : Int :=
  alternating (fun bs => readout bs
    (contractionWith (projectAlgebra c bs (a bs)) s eta gamma axis selection)) axis

/-- Any truncated component backend preserving the canonical primitive
operations computes the exact original owned scalar. No reconstruction
of the original coefficient table is needed. -/
theorem componentContractWith_eq (c : Nat) (a : List Bool → MarkedAlgebra A)
    (readout : List Bool → A → Int) (R : List Bool → Poly → A → Prop)
    (s : Scheme I H) (eta gamma : H) (axis : Nat) (selection : Mask)
    (h : ∀ bs, bs.length = axis → Interpretation (truncatedAlgebra c) (a bs) (R bs))
    (hr : ∀ bs, bs.length = axis → ∀ p q, R bs p q → readout bs q = observe (fun _ => 1) p) :
    componentContractWith c a readout s eta gamma axis selection =
      schemeContract s eta gamma axis c selection := by
  change _ = ownedSum c axis (contractionWith sparseAlgebra s eta gamma axis selection)
  rw [ownedSum_components]
  unfold componentContractWith
  apply alternating_congr
  intro bs hbs
  have h1 := contractionWith_related (component_interpretation c bs) s eta gamma axis selection
  have h2 := contractionWith_related (projectAlgebra_related c bs (h bs hbs)) s eta gamma axis selection
  rw [hr bs hbs _ _ h2]
  exact component_refines_read c bs _ _ h1

/-- Keep all component buffers live and perform the marked contraction
once, sharing factor production, retrieval checks and assignment traversal. -/
def componentFamilyContractWith (c : Nat) (a : Mask → MarkedAlgebra A)
    (readout : Mask → A → Int) (s : Scheme I H) (eta gamma : H)
    (axis : Nat) (selection : Mask) : Int :=
  let ms := words axis
  familyReadout ms readout
    (contractionWith (familyAlgebra ms (fun bs => projectAlgebra c bs (a bs)))
      s eta gamma axis selection)

theorem componentFamilyContractWith_eq (c : Nat) (a : Mask → MarkedAlgebra A)
    (readout : Mask → A → Int) (R : Mask → Poly → A → Prop)
    (s : Scheme I H) (eta gamma : H) (axis : Nat) (selection : Mask)
    (h : ∀ bs, bs.length = axis → Interpretation (truncatedAlgebra c) (a bs) (R bs))
    (hr : ∀ bs, bs.length = axis → ∀ p q, R bs p q → readout bs q = observe (fun _ => 1) p) :
    componentFamilyContractWith c a readout s eta gamma axis selection =
      schemeContract s eta gamma axis c selection := by
  let rel := fun bs p v => ∃ q, ComponentRefines c bs p q ∧ R bs q v
  have hi (bs : Mask) (hm : bs ∈ words axis) :
      Interpretation sparseAlgebra (projectAlgebra c bs (a bs)) (rel bs) :=
    (component_interpretation c bs).trans
      (projectAlgebra_related c bs (h bs ((mem_words axis bs).mp hm)))
  have hv := contractionWith_related
    (family_interpretation (words axis) _ sparseAlgebra rel hi) s eta gamma axis selection
  obtain ⟨f,hf,hrel⟩ := hv
  unfold componentFamilyContractWith
  dsimp only
  rw [hf, familyReadout_map]
  change _ = ownedSum c axis (contractionWith sparseAlgebra s eta gamma axis selection)
  rw [ownedSum_components]
  apply alternating_congr
  intro bs hbs
  obtain ⟨q,hq,hrq⟩ := hrel bs ((mem_words axis bs).mpr hbs)
  rw [hr bs hbs _ _ hrq]
  exact component_refines_read c bs _ _ hq

/-- Reference execution in the existing sparse coefficient representation,
with projected insertions and truncated multiplication throughout. -/
def schemeContractComponents (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) : Int :=
  componentFamilyContractWith cap (fun _ => truncatedAlgebra cap)
    (fun _ => observe (fun _ => 1)) s eta gamma axis selection

theorem schemeContractComponents_eq (s : Scheme I H) (eta gamma : H)
    (axis cap : Nat) (selection : Mask) :
    schemeContractComponents s eta gamma axis cap selection =
      schemeContract s eta gamma axis cap selection := by
  unfold schemeContractComponents
  apply componentFamilyContractWith_eq cap _ _ (fun _ p q => p = q)
  · intro bs _
    exact ⟨rfl, fun _ _ => rfl, fun _ _ _ _ h => congrArg _ h,
      fun _ _ _ _ h k => by rw [h,k], fun _ _ h => congrArg _ h,
      fun _ _ _ _ h k => by rw [h,k]⟩
  · intro bs _ p q hp
    subst q
    rfl

def countWithSchemeComponents (s : Scheme I H) (cap : Nat) : Int :=
  countWithContraction s (List.range s.width) cap
    (fun eta gamma axis mask => schemeContractComponents s eta gamma axis cap mask)

theorem countWithSchemeComponents_eq (s : Scheme I H) (cap : Nat) :
    countWithSchemeComponents s cap = countWithScheme s cap :=
  countWithContraction_congr s (List.range s.width) cap _ _
    (fun eta gamma axis mask => schemeContractComponents_eq s eta gamma axis cap mask)

#print axioms componentContractWith_eq
#print axioms componentFamilyContractWith_eq
#print axioms schemeContractComponents_eq
#print axioms countWithSchemeComponents_eq
end GIR.Counting
