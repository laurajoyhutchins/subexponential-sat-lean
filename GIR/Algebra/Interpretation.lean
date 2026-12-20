import GIR.Algebra.Evaluation
import GIR.Foundations.ResourceFold

/-! Operations and relational interpretation for marked polynomials.
The interface describes executable operations, not a ring instance on raw lists.
A refinement supplies the laws actually needed by the construction. -/
namespace GIR.Algebra

structure MarkedAlgebra (A : Type) where
  zero : A
  constant : Nat → Int → A
  insert : Exponent → Int → A → A
  add : A → A → A
  neg : A → A
  mul : A → A → A

def sparseAlgebra : MarkedAlgebra Poly :=
  ⟨[], scalar, insertTerm, add, neg, mul⟩

def scalarAlgebra : MarkedAlgebra Int :=
  ⟨0, fun _ z => z, fun _ c a => c + a, Int.add, Int.neg, Int.mul⟩

/-- A relation rather than raw representation equality permits extensional
coefficient equivalence and representations with different normalization. -/
structure Interpretation (a : MarkedAlgebra A) (b : MarkedAlgebra B)
    (R : A → B → Prop) : Prop where
  zero : R a.zero b.zero
  constant : ∀ w z, R (a.constant w z) (b.constant w z)
  insert : ∀ e c p q, R p q → R (a.insert e c p) (b.insert e c q)
  add : ∀ p q p' q', R p q → R p' q' → R (a.add p p') (b.add q q')
  neg : ∀ p q, R p q → R (a.neg p) (b.neg q)
  mul : ∀ p q p' q', R p q → R p' q' → R (a.mul p p') (b.mul q q')

/-- Compose primitive preservation without reconstructing the intermediate
representation. The intermediate witness is proof-only. -/
theorem Interpretation.trans {a : MarkedAlgebra A} {b : MarkedAlgebra B}
    {c : MarkedAlgebra C} {R : A → B → Prop} {S : B → C → Prop}
    (h : Interpretation a b R) (k : Interpretation b c S) :
    Interpretation a c (fun p r => ∃ q, R p q ∧ S q r) := by
  constructor
  · exact ⟨b.zero,h.zero,k.zero⟩
  · intro w z; exact ⟨b.constant w z,h.constant w z,k.constant w z⟩
  · intro e z p r hr
    obtain ⟨q,hq,kq⟩ := hr
    exact ⟨b.insert e z q,h.insert e z p q hq,k.insert e z q r kq⟩
  · intro p r p' r' hr hr'
    obtain ⟨q,hq,kq⟩ := hr
    obtain ⟨q',hq',kq'⟩ := hr'
    exact ⟨b.add q q',h.add p q p' q' hq hq',k.add q r q' r' kq kq'⟩
  · intro p r hr
    obtain ⟨q,hq,kq⟩ := hr
    exact ⟨b.neg q,h.neg p q hq,k.neg q r kq⟩
  · intro p r p' r' hr hr'
    obtain ⟨q,hq,kq⟩ := hr
    obtain ⟨q',hq',kq'⟩ := hr'
    exact ⟨b.mul q q',h.mul p q p' q' hq hq',k.mul q r q' r' kq kq'⟩

theorem fold_map_related (R : A → B → Prop)
    (f : A → A → A) (g : B → B → B)
    (step : ∀ a b c d, R a b → R c d → R (f a c) (g b d))
    (u : X → A) (v : X → B) (hu : ∀ x, R (u x) (v x))
    (xs : List X) (a : A) (b : B) (h : R a b) :
    R ((xs.map u).foldl f a) ((xs.map v).foldl g b) := by
  rw [List.foldl_map, List.foldl_map]
  exact GIR.foldl_related R (fun p x => f p (u x)) (fun q x => g q (v x))
    xs a b h (fun p q x _ hp => step p q (u x) (v x) hp (hu x))

def MarkedAlgebra.product (a : MarkedAlgebra A) (w : Nat) (xs : List A) : A :=
  xs.foldl a.mul (a.constant w 1)

theorem product_map_related {a : MarkedAlgebra A} {b : MarkedAlgebra B}
    {R : A → B → Prop} (h : Interpretation a b R) (w : Nat)
    (xs : List X) (f : X → A) (g : X → B) (hf : ∀ x, R (f x) (g x)) :
    R (a.product w (xs.map f)) (b.product w (xs.map g)) :=
  fold_map_related R a.mul b.mul h.mul f g hf xs _ _ (h.constant w 1)

theorem product_append_map_related {a : MarkedAlgebra A} {b : MarkedAlgebra B}
    {R : A → B → Prop} (h : Interpretation a b R) (w : Nat)
    (xs : List X) (ys : List Y)
    (f : X → A) (g : X → B) (u : Y → A) (v : Y → B)
    (hf : ∀ x, R (f x) (g x)) (hu : ∀ y, R (u y) (v y)) :
    R (a.product w (xs.map f ++ ys.map u))
      (b.product w (xs.map g ++ ys.map v)) := by
  unfold MarkedAlgebra.product
  simp only [List.foldl_append]
  exact fold_map_related R a.mul b.mul h.mul u v hu ys _ _
    (fold_map_related R a.mul b.mul h.mul f g hf xs _ _ (h.constant w 1))

/-- All-ones evaluation is valid for every raw sparse list, including
duplicate keys. It is not by itself an owned-coefficient observation. -/
theorem sparse_scalar_interpretation :
    Interpretation sparseAlgebra scalarAlgebra (fun p z => atOne p = z) := by
  constructor
  · rfl
  · intro w z
    exact scalar_atOne w z
  · intro e c p q hp
    change atOne (insertTerm e c p) = c + q
    rw [insert_atOne, hp]
  · intro p q p' q' hp hp'
    change atOne (add p p') = q + q'
    rw [add_atOne, hp, hp']
  · intro p q hp
    change atOne (neg p) = -q
    rw [neg_atOne, hp]
  · intro p q p' q' hp hp'
    change atOne (mul p p') = q * q'
    rw [mul_atOne, hp, hp']

#print axioms product_append_map_related
#print axioms sparse_scalar_interpretation
end GIR.Algebra
