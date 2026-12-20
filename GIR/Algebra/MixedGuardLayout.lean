import GIR.Algebra.OwnershipQuotient

/-! Mixed guard widths for the two branches of an ownership-axis split.
A truncated axis needs radix `2*c+1`, rather than the saturating
radix `2*c+3`. The final active digit is always truncated. This is
an exact routing and allocation certificate, not a numbered machine. -/
namespace GIR.Algebra.OwnershipQuotient.MixedGuard

/-- `true` means truncated; `false` means saturating. -/
def radix (c : Nat) (truncated : Bool) : Nat :=
  if truncated then 2*c+1 else 2*c+3

def maxDigit (c : Nat) (truncated : Bool) : Nat :=
  if truncated then c else c+1

theorem radix_pos (c : Nat) (b : Bool) : 0 < radix c b := by
  cases b <;> simp [radix] <;> omega

theorem pair_lt (c : Nat) (b : Bool) (x y : Nat)
    (hx : x ≤ maxDigit c b) (hy : y ≤ maxDigit c b) : x+y < radix c b := by
  cases b <;> simp [radix, maxDigit] at * <;> omega

/-- The final coordinate is the most significant digit. -/
def rank (c : Nat) : List Bool → List Nat → Nat
  | [], ds => ds.headD 0
  | b::bs, d::ds => d + radix c b * rank c bs ds
  | _::_, [] => 0

/-- Legal physical keys, including the active truncating digit. -/
def Key (c : Nat) : List Bool → List Nat → Prop
  | [], [d] => d ≤ c
  | b::bs, d::ds => d ≤ maxDigit c b ∧ Key c bs ds
  | _, _ => False

def unrank (c : Nat) : List Bool → Nat → List Nat
  | [], i => [i]
  | b::bs, i => i % radix c b :: unrank c bs (i / radix c b)

def projectDigit (c : Nat) (b : Bool) (d : Nat) : Option Nat :=
  if b then (if d ≤ c then some d else none) else some (min (c+1) d)

def project (c : Nat) : List Bool → List Nat → Option (List Nat)
  | [], d::_ => (projectDigit c true d).map fun k => [k]
  | b::bs, d::ds => (projectDigit c b d).bind fun k =>
      (project c bs ds).map (k::·)
  | _, [] => none

def route (c : Nat) (axes : List Bool) (i : Nat) : Option Nat :=
  (project c axes (unrank c axes i)).map (rank c axes)

/-- Adding the packed ranks introduces no cross-axis carry for two legal
keys. The active digit has no radix restriction because it is last. -/
theorem unrank_add_rank (c : Nat) (axes : List Bool) (x y : List Nat)
    (hx : Key c axes x) (hy : Key c axes y) :
    unrank c axes (rank c axes x + rank c axes y) = List.zipWith (·+·) x y := by
  induction axes generalizing x y with
  | nil =>
    cases x with
    | nil => simp [Key] at hx
    | cons d ds =>
      cases ds with
      | cons e es => simp [Key] at hx
      | nil =>
        cases y with
        | nil => simp [Key] at hy
        | cons f fs =>
          cases fs with
          | cons g gs => simp [Key] at hy
          | nil => rfl
  | cons b bs ih =>
    cases x with
    | nil => simp [Key] at hx
    | cons d ds =>
      cases y with
      | nil => simp [Key] at hy
      | cons e es =>
        obtain ⟨hd, hs⟩ := hx
        obtain ⟨he, ht⟩ := hy
        have hr := radix_pos c b
        have hsum := pair_lt c b d e hd he
        have h : d + radix c b * rank c bs ds +
            (e + radix c b * rank c bs es) =
            radix c b * (rank c bs ds + rank c bs es) + (d+e) := by
          rw [Nat.mul_add]; omega
        simp only [rank, unrank, List.zipWith_cons_cons]
        rw [h, Nat.mul_add_mod, Nat.mul_add_div hr, Nat.mod_eq_of_lt hsum,
          Nat.div_eq_of_lt hsum, Nat.add_zero, ih ds es hs ht]

/-- Number of retained digits; the active coordinate has no guard padding. -/
def guardCells (c : Nat) : List Bool → Nat
  | [] => c+1
  | b::bs => radix c b * guardCells c bs

theorem rank_lt (c : Nat) (axes : List Bool) (x : List Nat) (hx : Key c axes x) :
    rank c axes x < guardCells c axes := by
  induction axes generalizing x with
  | nil =>
    cases x with
    | nil => simp [Key] at hx
    | cons d ds =>
      cases ds with
      | nil => simpa [rank, guardCells, Key] using Nat.lt_succ_of_le hx
      | cons e es => simp [Key] at hx
  | cons b bs ih =>
    cases x with
    | nil => simp [Key] at hx
    | cons d ds =>
      obtain ⟨hd, hs⟩ := hx
      have h := Nat.mul_le_mul_left (radix c b) (Nat.succ_le_of_lt (ih ds hs))
      have hrad := pair_lt c b d 0 hd (Nat.zero_le _)
      simp only [Nat.add_zero] at hrad
      simp only [rank, guardCells, Nat.mul_succ] at h ⊢
      omega

/-- The guard embedding is injective on physical keys. -/
theorem unrank_rank (c : Nat) (axes : List Bool) (x : List Nat) (hx : Key c axes x) :
    unrank c axes (rank c axes x) = x := by
  induction axes generalizing x with
  | nil =>
    cases x with
    | nil => simp [Key] at hx
    | cons d ds =>
      cases ds with
      | nil => rfl
      | cons e es => simp [Key] at hx
  | cons b bs ih =>
    cases x with
    | nil => simp [Key] at hx
    | cons d ds =>
      obtain ⟨hd, hs⟩ := hx
      have h := pair_lt c b d 0 hd (Nat.zero_le _)
      simp only [Nat.add_zero] at h
      simp only [rank, unrank]
      rw [Nat.add_comm d, Nat.mul_add_mod, Nat.mul_add_div (radix_pos c b),
        Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, Nat.add_zero, ih ds hs]

theorem rank_injective (c : Nat) (axes : List Bool) (x y : List Nat)
    (hx : Key c axes x) (hy : Key c axes y) (h : rank c axes x = rank c axes y) : x = y := by
  rw [← unrank_rank c axes x hx, ← unrank_rank c axes y hy, h]

/-- Exact rank-pair routing for arbitrary mixtures of saturated and
truncated axes, including discarded terms. -/
theorem route_pair (c : Nat) (axes : List Bool) (x y : List Nat)
    (hx : Key c axes x) (hy : Key c axes y) :
    route c axes (rank c axes x + rank c axes y) =
      (project c axes (List.zipWith (·+·) x y)).map (rank c axes) := by
  unfold route
  rw [unrank_add_rank c axes x y hx hy]

/-- The all-saturating prefix has exactly the incumbent projection. -/
theorem project_incumbent (c a : Nat) (ds : List Nat) :
    project c (List.replicate a false) ds = OwnershipQuotient.project c a ds := by
  induction a generalizing ds with
  | zero => cases ds <;> simp [project, projectDigit, OwnershipQuotient.project]
  | succ a ih =>
    cases ds with
    | nil => rfl
    | cons d ds => simp [project, projectDigit, List.replicate_succ, ih, OwnershipQuotient.project]

/-- Total number of retained guard digits summed over component leaves.
`truncated` counts additional low axes; the final active digit contributes
only `c+1` cells. Depth zero is the original guarded allocation. -/
def leafVolume (c : Nat) : Nat → Nat → Nat → Nat
  | 0, a, t => (c+1)*(2*c+3)^a*(2*c+1)^t
  | _+1, 0, t => (c+1)*(2*c+1)^t
  | d+1, a+1, t => leafVolume c d a t + leafVolume c d a (t+1)

theorem leafVolume_eq (c depth a t : Nat) :
    leafVolume c depth a t =
      (c+1)*(2*c+3)^(a-min depth a)*(2*c+2)^(min depth a)*(2*c+1)^t := by
  induction depth generalizing a t with
  | zero => simp [leafVolume]
  | succ d ih =>
    cases a with
    | zero => simp [leafVolume]
    | succ a =>
      rw [leafVolume, ih, ih]
      have hmin : min (d+1) (a+1) = min d a + 1 := by omega
      have hsub : a+1-(min d a+1) = a-min d a := by omega
      rw [hmin, hsub, Nat.pow_succ (2*c+2), Nat.pow_succ (2*c+1)]
      let K := (c+1)*(2*c+3)^(a-min d a)*(2*c+2)^(min d a)*(2*c+1)^t
      calc
        _ = K + K*(2*c+1) := by dsimp [K]; ac_rfl
        _ = K*(1+(2*c+1)) := by simpa only [Nat.mul_one] using (Nat.mul_add K 1 (2*c+1)).symm
        _ = K*(2*c+2) := by congr 1; omega
        _ = _ := by dsimp [K]; ac_rfl

/-- The largest potential leaf is the all-low branch. This counts guard
cells, not integer bits or the simultaneously live transform buffers. -/
def peakLeaf (c : Nat) : Nat → Nat → Nat → Nat
  | 0, a, t => (c+1)*(2*c+3)^a*(2*c+1)^t
  | _+1, 0, t => (c+1)*(2*c+1)^t
  | d+1, a+1, t => max (peakLeaf c d a t) (peakLeaf c d a (t+1))

theorem peakLeaf_eq (c depth a t : Nat) :
    peakLeaf c depth a t =
      (c+1)*(2*c+3)^(a-min depth a)*(2*c+1)^(t+min depth a) := by
  induction depth generalizing a t with
  | zero => simp [peakLeaf]
  | succ d ih =>
    cases a with
    | zero => simp [peakLeaf]
    | succ a =>
      rw [peakLeaf, ih, ih]
      have hmin : min (d+1) (a+1) = min d a + 1 := by omega
      have hsub : a+1-(min d a+1) = a-min d a := by omega
      rw [hmin, hsub, show t+1+min d a = t+(min d a+1) by omega]
      apply Nat.max_eq_right
      rw [show t+(min d a+1) = (t+min d a)+1 by omega, Nat.pow_succ]
      rw [← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by omega)

#print axioms unrank_add_rank
#print axioms rank_lt
#print axioms rank_injective
#print axioms route_pair
#print axioms project_incumbent
#print axioms leafVolume_eq
#print axioms peakLeaf_eq
end GIR.Algebra.OwnershipQuotient.MixedGuard
