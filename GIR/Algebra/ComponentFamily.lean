import GIR.Algebra.ProjectedComponents
import GIR.Foundations.BitWords

/-! Product of independently projected marked algebras. The component
buffers stay in reduced coordinates while the surrounding computation is
performed once. The masks are shared by all buffers. -/
namespace GIR.Algebra.OwnershipQuotient
open GIR.RobustRetrieval

private def mapFamily (ms : List Mask) (f : Mask → A → B) (xs : List A) : List B :=
  ms.zipWith f xs

private def zipFamily (ms : List Mask) (f : Mask → A → B → C)
    (xs : List A) (ys : List B) : List C :=
  (ms.zip xs).zipWith (fun p y => f p.1 p.2 y) ys

private theorem mapFamily_map (ms : List Mask) (f : Mask → A → B) (x : Mask → A) :
    mapFamily ms f (ms.map x) = ms.map (fun m => f m (x m)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [mapFamily] at ih ⊢
                    simp [ih]

private theorem zipFamily_map (ms : List Mask) (f : Mask → A → B → C)
    (x : Mask → A) (y : Mask → B) :
    zipFamily ms f (ms.map x) (ms.map y) = ms.map (fun m => f m (x m) (y m)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [zipFamily] at ih ⊢
                    simp [ih]

/-- Pointwise operations retain one buffer per component, without an
intermediate conversion to the original dense coefficient table. -/
def familyAlgebra (ms : List Mask) (a : Mask → MarkedAlgebra A) : MarkedAlgebra (List A) :=
  ⟨ms.map (fun m => (a m).zero),
    fun w z => ms.map (fun m => (a m).constant w z),
    fun e z => mapFamily ms (fun m => (a m).insert e z),
    zipFamily ms (fun m => (a m).add),
    mapFamily ms (fun m => (a m).neg),
    zipFamily ms (fun m => (a m).mul)⟩

/-- The proof-only function indexes the actual buffer list. It is not
materialized by the executable algebra. -/
def FamilyRefines (ms : List Mask) (R : Mask → P → A → Prop) (p : P) (xs : List A) : Prop :=
  ∃ f : Mask → A, xs = ms.map f ∧ ∀ m ∈ ms, R m p (f m)

/-- Product construction for the existing six-operation interpretation.
This applies to arbitrary certified component representations. -/
theorem family_interpretation (ms : List Mask) (a : Mask → MarkedAlgebra A)
    (src : MarkedAlgebra P) (R : Mask → P → A → Prop)
    (h : ∀ m ∈ ms, Interpretation src (a m) (R m)) :
    Interpretation src (familyAlgebra ms a) (FamilyRefines ms R) := by
  constructor
  · exact ⟨fun m => (a m).zero, rfl, fun m hm => (h m hm).zero⟩
  · intro w z
    exact ⟨fun m => (a m).constant w z, rfl, fun m hm => (h m hm).constant w z⟩
  · intro e z p xs hx
    obtain ⟨f,rfl,hf⟩ := hx
    refine ⟨fun m => (a m).insert e z (f m), mapFamily_map .., ?_⟩
    intro m hm
    exact (h m hm).insert e z p (f m) (hf m hm)
  · intro p xs q ys hx hy
    obtain ⟨f,rfl,hf⟩ := hx
    obtain ⟨g,rfl,hg⟩ := hy
    refine ⟨fun m => (a m).add (f m) (g m), zipFamily_map ms (fun m => (a m).add) f g, ?_⟩
    intro m hm
    exact (h m hm).add p (f m) q (g m) (hf m hm) (hg m hm)
  · intro p xs hx
    obtain ⟨f,rfl,hf⟩ := hx
    refine ⟨fun m => (a m).neg (f m), mapFamily_map .., ?_⟩
    intro m hm
    exact (h m hm).neg p (f m) (hf m hm)
  · intro p xs q ys hx hy
    obtain ⟨f,rfl,hf⟩ := hx
    obtain ⟨g,rfl,hg⟩ := hy
    refine ⟨fun m => (a m).mul (f m) (g m), zipFamily_map ms (fun m => (a m).mul) f g, ?_⟩
    intro m hm
    exact (h m hm).mul p (f m) q (g m) (hf m hm) (hg m hm)

/-- Sign of the inclusion-exclusion component. -/
def componentSign : Mask → Int
  | [] => 1
  | b::bs => if b then -componentSign bs else componentSign bs

private theorem sum_map_neg (ms : List Mask) (f : Mask → Int) :
    (ms.map (fun m => -f m)).sum = -(ms.map f).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih => simp [ih, Int.neg_add]

theorem alternating_words (axis : Nat) (f : Mask → Int) :
    alternating f axis = ((words axis).map fun m => componentSign m * f m).sum := by
  induction axis generalizing f with
  | zero => simp [alternating, words, componentSign]
  | succ a ih =>
    simp only [alternating, ih, words, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, componentSign, Bool.false_eq_true, ite_false,
      ite_true, Int.neg_mul, sum_map_neg, Int.sub_eq_add_neg]

/-- Read the signed scalar directly from the independent buffers. -/
def familyReadout (ms : List Mask) (readout : Mask → A → Int) (xs : List A) : Int :=
  (mapFamily ms (fun m v => componentSign m * readout m v) xs).sum

theorem familyReadout_map (axis : Nat) (readout : Mask → A → Int) (f : Mask → A) :
    familyReadout (words axis) readout ((words axis).map f) = alternating (fun m => readout m (f m)) axis := by
  rw [familyReadout, mapFamily_map, alternating_words]

#print axioms family_interpretation
#print axioms familyReadout_map
end GIR.Algebra.OwnershipQuotient
