import GIR.Algebra.BoundedCoefficients

/-! Direct signed readout of the ownership quotient through independent
truncated components. No inverse coordinate transform is required when
only the owned scalar is requested. -/
namespace GIR.Algebra.OwnershipQuotient

/-- A true mask entry requires a low degree; false forgets the coordinate.
The final active coordinate is always low. Missing coordinates reject. -/
def componentAccept (c : Nat) : List Bool → Exponent → Bool
  | [], d::_ => decide (d ≤ c)
  | b::bs, d::ds => (!b || decide (d ≤ c)) && componentAccept c bs ds
  | _, [] => false

/-- Visit independent components with alternating signs, without building
an archive of masks. The true branch is subtracted. -/
def alternating (f : List Bool → Int) : Nat → Int
  | 0 => f []
  | a+1 => alternating (fun bs => f (false::bs)) a -
      alternating (fun bs => f (true::bs)) a

private theorem alternating_zero (a : Nat) : alternating (fun _ => 0) a = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [alternating, ih]

theorem alternating_congr (a : Nat) (f g : List Bool → Int)
    (h : ∀ bs, bs.length = a → f bs = g bs) : alternating f a = alternating g a := by
  induction a generalizing f g with
  | zero => exact h [] rfl
  | succ a ih =>
    simp only [alternating]
    rw [ih _ _ (fun bs hbs => h (false::bs) (by simp [hbs])),
        ih _ _ (fun bs hbs => h (true::bs) (by simp [hbs]))]

/-- Inclusion-exclusion is the original first-low-coordinate indicator,
including arbitrary short or long exponent vectors. -/
theorem alternating_accept (c a : Nat) (e : Exponent) :
    alternating (fun bs => if componentAccept c bs e then 1 else 0) a =
      if owner c e = some a then 1 else 0 := by
  rw [owner_findIdx]
  induction a generalizing e with
  | zero => cases e <;> simp [alternating, componentAccept, List.findIdx?_cons]
  | succ a ih =>
    cases e with
    | nil => simpa [componentAccept] using alternating_zero (a+1)
    | cons d ds =>
      simp only [alternating, componentAccept, Bool.not_false, Bool.true_or, Bool.true_and,
        Bool.not_true, Bool.false_or, List.findIdx?_cons]
      by_cases h : d ≤ c
      · simp [h]
      · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
          alternating_zero, Int.sub_zero]
        rw [ih]
        cases ds.findIdx? (fun d => decide (d ≤ c)) <;> simp

/-- Forget unselected coordinates and retain the selected low degrees.
All retained axes are truncated; even forgotten coordinates must exist. -/
def componentKey (c : Nat) : List Bool → Exponent → Option Exponent
  | [], d::_ => if d ≤ c then some [d] else none
  | b::bs, d::ds => if b then
      if d ≤ c then (componentKey c bs ds).map (d::·) else none
    else componentKey c bs ds
  | _, [] => none

/-- A reduced key is rejected if any coordinate overflows. -/
def truncateKey (c : Nat) : Exponent → Option Exponent
  | [] => some []
  | d::ds => if d ≤ c then (truncateKey c ds).map (d::·) else none

theorem componentKey_accept (c : Nat) (bs : List Bool) (e : Exponent) :
    (componentKey c bs e).isSome = componentAccept c bs e := by
  induction bs generalizing e with
  | nil => cases e with
    | nil => rfl
    | cons d ds => by_cases hd : d ≤ c <;> simp [componentKey, componentAccept, hd]
  | cons b bs ih =>
    cases e with
    | nil => rfl
    | cons d ds => cases b <;> by_cases hd : d ≤ c <;> simp [componentKey, componentAccept, hd, ih]

/-- Projection commutes with multiplication, including all rejected cases.
The dimension is fixed by the mask, not by the input monomial length. -/
theorem componentKey_add (c : Nat) (bs : List Bool) (x y : Exponent) :
    componentKey c bs (List.zipWith (·+·) x y) =
      (componentKey c bs x).bind (fun p => (componentKey c bs y).bind fun q =>
        truncateKey c (List.zipWith (·+·) p q)) := by
  induction bs generalizing x y with
  | nil =>
    cases x with
    | nil => rfl
    | cons d ds =>
      cases y with
      | nil => by_cases hd : d ≤ c <;> simp [componentKey, hd]
      | cons e es =>
        by_cases hd : d ≤ c <;> by_cases he : e ≤ c <;> by_cases hs : d+e ≤ c <;>
          simp_all [componentKey, truncateKey, Nat.not_le.mpr] <;> omega
  | cons b bs ih =>
    cases x with
    | nil => rfl
    | cons d ds =>
      cases y with
      | nil => cases b <;> by_cases hd : d ≤ c <;> simp [componentKey, hd]
      | cons e es =>
        cases b with
        | false => exact ih ds es
        | true =>
          have ht := ih ds es
          clear ih
          cases hx : componentKey c bs ds <;> cases hy : componentKey c bs es <;>
            by_cases hd : d ≤ c <;> by_cases he : e ≤ c <;> by_cases hs : d+e ≤ c <;>
            simp_all [componentKey, truncateKey, Nat.not_le.mpr] <;> omega

/-- Pull any reduced-key observation back to the original monomials. -/
def componentPull (c : Nat) (bs : List Bool) (w : Exponent → Int) (e : Exponent) : Int :=
  (componentKey c bs e).elim 0 w

def componentObserve (c : Nat) (bs : List Bool) (w : Exponent → Int) (p : Poly) : Int :=
  observe (componentPull c bs w) p

def truncatedPull (c : Nat) (w : Exponent → Int) (e f : Exponent) : Int :=
  (truncateKey c (List.zipWith (·+·) e f)).elim 0 w

theorem componentPull_mul (c : Nat) (bs : List Bool) (w : Exponent → Int) (e f : Exponent) :
    componentPull c bs w (List.zipWith (·+·) e f) =
      componentPull c bs (fun x => componentPull c bs (truncatedPull c w x) f) e := by
  unfold componentPull truncatedPull
  rw [componentKey_add]
  cases componentKey c bs e <;> cases componentKey c bs f <;> rfl

private theorem observe_zeroWeight (p : Poly) : observe (fun _ => 0) p = 0 := by
  simpa using observe_weight_mul p (fun _ => 0) 0

/-- All products can be performed directly in reduced coordinates. This
is a coefficientwise law, not merely equality of the final scalar. -/
theorem componentObserve_mul (c : Nat) (bs : List Bool) (w : Exponent → Int) (p q : Poly) :
    componentObserve c bs w (mul p q) =
      componentObserve c bs (fun e => componentObserve c bs (truncatedPull c w e) q) p := by
  unfold componentObserve
  rw [observe_mul]
  apply observe_congr
  intro e
  cases h : componentKey c bs e with
  | none =>
    have hz : ∀ f, componentPull c bs w (List.zipWith (·+·) e f) = 0 := by
      intro f
      rw [componentPull_mul]
      simp [componentPull, h]
    rw [observe_congr q _ _ hz, observe_zeroWeight]
    simp [componentPull, h]
  | some r =>
    simp only [componentPull, h, Option.elim_some]
    apply observe_congr
    intro f
    change componentPull c bs w (List.zipWith (·+·) e f) = _
    rw [componentPull_mul]
    simp [componentPull, h]

/-- Each component readout is a linear observation of the original
polynomial. Its implementation may use any certified truncated product. -/
def componentRead (c : Nat) (bs : List Bool) (p : Poly) : Int :=
  observe (fun e => if componentAccept c bs e then 1 else 0) p

theorem componentRead_observe (c : Nat) (bs : List Bool) (p : Poly) :
    componentRead c bs p = componentObserve c bs (fun _ => 1) p := by
  apply observe_congr
  intro e
  rw [← componentKey_accept c bs e]
  cases h : componentKey c bs e <;> simp [componentPull, h]

private theorem alternating_observe (a : Nat) (p : Poly) (f : List Bool → Exponent → Int) :
    alternating (fun bs => observe (f bs) p) a =
      observe (fun e => alternating (fun bs => f bs e) a) p := by
  induction a generalizing f with
  | zero => rfl
  | succ a ih =>
    simp only [alternating, ih]
    have h (g : Exponent → Int) : observe (fun e => -g e) p = -observe g p := by
      simpa using (observe_weight_mul p g (-1))
    simp only [Int.sub_eq_add_neg, observe_weight_add, h]

theorem ownedSum_components (c a : Nat) (p : Poly) :
    ownedSum c a p = alternating (fun bs => componentRead c bs p) a := by
  unfold componentRead
  rw [alternating_observe, ownedSum_observe]
  apply observe_congr
  intro e
  rw [alternating_accept]
  simp

#print axioms componentKey_add
#print axioms componentObserve_mul
#print axioms componentRead_observe
#print axioms ownedSum_components
end GIR.Algebra.OwnershipQuotient
