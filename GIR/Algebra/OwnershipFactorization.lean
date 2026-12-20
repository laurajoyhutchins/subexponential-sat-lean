import GIR.Algebra.ListCoefficients

/-! Exact one-axis factorization of the canonical signed ownership quotient.
The saturating axis splits into its low coefficients and its value at one.
This module concerns the integer coefficient algebra, not machine resources. -/
namespace GIR.Algebra.OwnershipQuotient

private theorem sum_append (m n : Nat) (f : Nat → Int) :
    cellSum (m+n) f = cellSum m f + cellSum n (fun j => f (m+j)) := by
  induction n with
  | zero => simp [cellSum]
  | succ n ih => rw [Nat.add_succ, cellSum, ih, cellSum, Int.add_assoc]

private theorem sum_blocks (m n : Nat) (f : Nat → Int) :
    cellSum (m*n) f = cellSum m (fun i => cellSum n (fun j => f (i*n+j))) := by
  induction m with
  | zero => simp [cellSum]
  | succ m ih => rw [Nat.succ_mul, sum_append, ih, cellSum]

private theorem sum_cell_blocks (c a : Nat) (f : Nat → Int) :
    cellSum (cells c (a+1)) f = cellSum (c+2) (fun d => cellSum (cells c a) (fun i => f (d*cells c a+i))) :=
  sum_blocks (c+2) (cells c a) f

private theorem sum_add (n : Nat) (f g : Nat → Int) :
    cellSum n (fun i => f i + g i) = cellSum n f + cellSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cellSum, ih]; omega

private theorem sum_mul_right (n : Nat) (f : Nat → Int) (z : Int) :
    cellSum n (fun i => f i * z) = cellSum n f * z := by
  simpa only [Int.mul_comm] using cellSum_mul_left n z f

private theorem sum_swap (m n : Nat) (f : Nat → Nat → Int) :
    cellSum m (fun i => cellSum n (f i)) = cellSum n (fun j => cellSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (cellSum_zero n).symm
  | succ m ih => simp only [cellSum, ih, sum_add]

/-- The contiguous outer digit block. Out-of-range digits read zero. -/
def slice (c a : Nat) (t : Table c (a+1)) (d : Nat) : Table c a :=
  fun k => read c (a+1) t (d*cells c a+k.val)

/-- Evaluation at one in the outer digit, retaining all inner coordinates. -/
def axisTotal (c a : Nat) (t : Table c (a+1)) : Table c a :=
  fun k => cellSum (c+2) (fun d => slice c a t d k)

/-- Reconstruct the saturated block by subtracting all low blocks.
The inverse uses only integer addition and subtraction. -/
def axisRestore (c a : Nat) (lo : Nat → Table c a) (total : Table c a) (d : Nat) : Table c a :=
  fun k => if d ≤ c then lo d k else total k - cellSum (c+1) (fun i => lo i k)

theorem axisRestore_slice (c a : Nat) (t : Table c (a+1)) (d : Nat) (hd : d < c+2) :
    axisRestore c a (slice c a t) (axisTotal c a t) d = slice c a t d := by
  funext k
  unfold axisRestore axisTotal
  split
  · rfl
  · have he : d = c+1 := by omega
    rw [he, cellSum]
    omega

private theorem slice_read (c a : Nat) (t : Table c (a+1)) (d i : Nat) (hi : i < cells c a) :
    read c a (slice c a t d) i = read c (a+1) t (d*cells c a+i) := by
  simp [read, hi, slice]

private theorem block_digits (n d i : Nat) (hn : 0 < n) (hi : i < n) :
    (d*n+i)/n = d ∧ (d*n+i)%n = i := by
  rw [Nat.mul_comm d n, Nat.mul_add_div hn, Nat.mul_add_mod, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]
  simp

/-- The three-index multiplication tensor factors at the outer axis.
No dense routing tensor is constructed by this observation. -/
theorem blockProduct (c a d e i j : Nat) (hi : i < cells c a) (hj : j < cells c a) :
    cellProduct c (a+1) (d*cells c a+i) (e*cells c a+j) =
      (cellProduct c a i j).map (fun k => min (c+1) (d+e)*cells c a+k) := by
  rw [cellProduct_succ, (block_digits _ _ _ (cells_pos c a) hi).1,
    (block_digits _ _ _ (cells_pos c a) hi).2,
    (block_digits _ _ _ (cells_pos c a) hj).1,
    (block_digits _ _ _ (cells_pos c a) hj).2]

private theorem cellProduct_lt (c a i j k : Nat) (h : cellProduct c a i j = some k) :
    k < cells c a := by
  unfold cellProduct at h
  cases hp : combine c a (decode c a i) (decode c a j) with
  | none => simp [hp] at h
  | some p =>
    simp [hp] at h
    rw [← h]
    exact project_index_lt c a _ _ hp

private theorem blockIndicator (c a d e f i j k : Nat)
    (hi : i < cells c a) (hj : j < cells c a) (hk : k < cells c a) :
    (cellProduct c (a+1) (d*cells c a+i) (e*cells c a+j) = some (f*cells c a+k)) ↔
      min (c+1) (d+e) = f ∧ cellProduct c a i j = some k := by
  rw [blockProduct c a d e i j hi hj]
  cases h : cellProduct c a i j with
  | none => simp
  | some t =>
    simp only [Option.map_some, Option.some.injEq]
    have ht := cellProduct_lt c a i j t h
    constructor
    · intro he
      have hd := congrArg (fun x : Nat => x / cells c a) he
      have hm := congrArg (fun x : Nat => x % cells c a) he
      rw [(block_digits _ _ _ (cells_pos c a) ht).1,
        (block_digits _ _ _ (cells_pos c a) hk).1] at hd
      rw [(block_digits _ _ _ (cells_pos c a) ht).2,
        (block_digits _ _ _ (cells_pos c a) hk).2] at hm
      exact ⟨hd,hm⟩
    · rintro ⟨rfl,rfl⟩; rfl

/-- Regroup the exact original dense convolution by outer digit pairs. -/
theorem slice_convolve (c a f : Nat) (p q : Table c (a+1)) (hf : f < c+2) (k : Fin (cells c a)) :
    slice c a (convolve c (a+1) p q) f k =
      cellSum (c+2) (fun d => cellSum (c+2) (fun e =>
        if min (c+1) (d+e) = f then convolve c a (slice c a p d) (slice c a q e) k else 0)) := by
  have hfk : f*cells c a+k.val < cells c (a+1) := by
    have hh := Nat.mul_le_mul_right (cells c a) (show f+1 ≤ c+2 by omega)
    simp only [cells, Nat.add_mul, Nat.one_mul] at hh ⊢
    omega
  rw [show slice c a (convolve c (a+1) p q) f k =
    convolve c (a+1) p q ⟨f*cells c a+k.val,hfk⟩ by simp [slice, read, hfk]]
  -- Keep the canonical block reads as named functions during regrouping.
  change cellSum (cells c (a+1)) (fun i => read c (a+1) p i *
    cellSum (cells c (a+1)) (fun j => read c (a+1) q j *
      (if cellProduct c (a+1) i j = some (f*cells c a+k.val) then 1 else 0))) = _
  rw [sum_cell_blocks]
  apply cellSum_congr
  intro d hd
  -- Regroup the inner flat sum, then interchange the two finite loops.
  calc
    _ = cellSum (cells c a) (fun i => cellSum (c+2) (fun e =>
        read c (a+1) p (d*cells c a+i) * cellSum (cells c a) (fun j =>
          read c (a+1) q (e*cells c a+j) *
          (if cellProduct c (a+1) (d*cells c a+i) (e*cells c a+j) = some (f*cells c a+k.val) then 1 else 0)))) := by
      apply cellSum_congr
      intro i _
      rw [sum_cell_blocks, cellSum_mul_left]
    _ = _ := by
      rw [sum_swap]
      apply cellSum_congr
      intro e he
      by_cases h : min (c+1) (d+e) = f
      · simp only [h, ite_true]
        unfold convolve
        apply cellSum_congr
        intro i hi
        rw [slice_read c a p d i hi]
        congr 1
        apply cellSum_congr
        intro j hj
        rw [slice_read c a q e j hj]
        simp [blockIndicator c a d e f i j k.val hi hj k.isLt, h]
      · simp only [h, ite_false]
        apply Eq.trans _ (cellSum_zero (cells c a))
        apply cellSum_congr
        intro i hi
        rw [show cellSum (cells c a) (fun j => read c (a+1) q (e*cells c a+j) *
            (if cellProduct c (a+1) (d*cells c a+i) (e*cells c a+j) = some (f*cells c a+k.val) then 1 else 0)) = 0 by
          apply Eq.trans _ (cellSum_zero (cells c a))
          apply cellSum_congr
          intro j hj
          simp [blockIndicator c a d e f i j k.val hi hj k.isLt, h]]
        simp

private theorem sum_prefix (n m : Nat) (f : Nat → Int) (hm : m ≤ n) :
    cellSum n (fun i => if i < m then f i else 0) = cellSum m f := by
  induction n with
  | zero =>
    have h : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases h : m ≤ n
    · rw [cellSum, ih h]; simp [show ¬ n < m by omega]
    · have he : m = n+1 := by omega
      subst m
      exact cellSum_congr _ _ _ (by intro i hi; simp [hi])

/-- The low component is a truncated convolution in the outer digit.
This is a specification over inner table products, not a packed algorithm. -/
def axisLowProduct (c a : Nat) (p q : Table c (a+1)) (d : Nat) : Table c a :=
  fun k => cellSum (d+1) (fun i => convolve c a (slice c a p i) (slice c a q (d-i)) k)

theorem slice_convolve_low (c a d : Nat) (p q : Table c (a+1)) (hd : d ≤ c) :
    slice c a (convolve c (a+1) p q) d = axisLowProduct c a p q d := by
  funext k
  rw [slice_convolve c a d p q (by omega) k]
  unfold axisLowProduct
  have hinner : ∀ i < c+2,
      cellSum (c+2) (fun j => if min (c+1) (i+j) = d then convolve c a (slice c a p i) (slice c a q j) k else 0) =
        if i < d+1 then convolve c a (slice c a p i) (slice c a q (d-i)) k else 0 := by
    intro i _
    by_cases hi : i < d+1
    · simp only [hi, ite_true]
      calc
        _ = cellSum (c+2) (fun j => if d-i = j then convolve c a (slice c a p i) (slice c a q j) k else 0) := by
          apply cellSum_congr
          intro j _
          have he : min (c+1) (i+j) = d ↔ d-i = j := by omega
          simp [he]
        _ = _ := by rw [cellSum_delta]; simp [show d-i < c+2 by omega]
    · simp only [hi, ite_false]
      apply Eq.trans _ (cellSum_zero (c+2))
      apply cellSum_congr
      intro j _
      simp [show min (c+1) (i+j) ≠ d by omega]
  rw [cellSum_congr _ _ _ hinner, sum_prefix _ _ _ (by omega)]

private theorem read_sum (c a n : Nat) (ts : Nat → Table c a) (i : Nat) :
    read c a (fun k => cellSum n (fun d => ts d k)) i = cellSum n (fun d => read c a (ts d) i) := by
  by_cases hi : i < cells c a
  · simp [read, hi]
  · simp [read, hi, cellSum_zero]

private theorem convolve_sum_left (c a n : Nat) (ts : Nat → Table c a) (q : Table c a) (k : Fin (cells c a)) :
    convolve c a (fun i => cellSum n (fun d => ts d i)) q k =
      cellSum n (fun d => convolve c a (ts d) q k) := by
  unfold convolve
  calc
    _ = cellSum (cells c a) (fun i => cellSum n (fun d => read c a (ts d) i *
        cellSum (cells c a) (fun j => read c a q j * (if cellProduct c a i j = some k.val then 1 else 0)))) := by
      apply cellSum_congr
      intro i _
      rw [read_sum, sum_mul_right]
    _ = _ := sum_swap _ _ _

private theorem convolve_sum_right (c a n : Nat) (p : Table c a) (ts : Nat → Table c a) (k : Fin (cells c a)) :
    convolve c a p (fun i => cellSum n (fun d => ts d i)) k =
      cellSum n (fun d => convolve c a p (ts d) k) := by
  unfold convolve
  calc
    _ = cellSum (cells c a) (fun i => cellSum n (fun d => read c a p i *
        cellSum (cells c a) (fun j => read c a (ts d) j * (if cellProduct c a i j = some k.val then 1 else 0)))) := by
      apply cellSum_congr
      intro i _
      have he : cellSum (cells c a) (fun j => read c a (fun x => cellSum n (fun d => ts d x)) j *
          (if cellProduct c a i j = some k.val then 1 else 0)) =
          cellSum n (fun d => cellSum (cells c a) (fun j => read c a (ts d) j *
          (if cellProduct c a i j = some k.val then 1 else 0))) := by
        rw [← sum_swap]
        apply cellSum_congr
        intro j _
        rw [read_sum, sum_mul_right]
      rw [he, cellSum_mul_left]
    _ = _ := sum_swap _ _ _

/-- Evaluating the saturated digit at one commutes with the existing product. -/
theorem axisTotal_convolve (c a : Nat) (p q : Table c (a+1)) :
    axisTotal c a (convolve c (a+1) p q) = convolve c a (axisTotal c a p) (axisTotal c a q) := by
  funext k
  unfold axisTotal
  calc
    _ = cellSum (c+2) (fun f => cellSum (c+2) (fun d => cellSum (c+2) (fun e =>
        if min (c+1) (d+e) = f then convolve c a (slice c a p d) (slice c a q e) k else 0))) := by
      apply cellSum_congr
      intro f hf
      exact slice_convolve c a f p q hf k
    _ = cellSum (c+2) (fun d => cellSum (c+2) (fun e => cellSum (c+2) (fun f =>
        if min (c+1) (d+e) = f then convolve c a (slice c a p d) (slice c a q e) k else 0))) := by
      rw [sum_swap]
      apply cellSum_congr
      intro d _
      exact sum_swap _ _ _
    _ = cellSum (c+2) (fun d => cellSum (c+2) (fun e => convolve c a (slice c a p d) (slice c a q e) k)) := by
      apply cellSum_congr
      intro d _
      apply cellSum_congr
      intro e _
      rw [cellSum_delta]
      simp [show min (c+1) (d+e) < c+2 by omega]
    _ = _ := by
      rw [convolve_sum_left]
      apply cellSum_congr
      intro d _
      exact (convolve_sum_right c a (c+2) (slice c a p d) (slice c a q) k).symm

/-- The low product and one total product reconstruct every coefficient of
 the original dense product. The result is independent of any packed codec. -/
theorem axisFactorization (c a d : Nat) (p q : Table c (a+1)) (hd : d < c+2) :
    axisRestore c a (axisLowProduct c a p q) (convolve c a (axisTotal c a p) (axisTotal c a q)) d =
      slice c a (convolve c (a+1) p q) d := by
  rw [← axisTotal_convolve]
  funext k
  unfold axisRestore
  split
  · rename_i h
    exact congrFun (slice_convolve_low c a d p q h).symm k
  · have he : cellSum (c+1) (fun i => axisLowProduct c a p q i k) =
        cellSum (c+1) (fun i => slice c a (convolve c (a+1) p q) i k) := by
      apply cellSum_congr
      intro i hi
      exact congrFun (slice_convolve_low c a i p q (by omega)).symm k
    rw [he]
    have hh := congrFun (axisRestore_slice c a (convolve c (a+1) p q) d hd) k
    simp only [axisRestore, ‹¬ d ≤ c›, ite_false] at hh
    exact hh

/-- Canonical physical output layout for any certified component plan.
The inputs are observations of component buffers, not an alternative algebra. -/
def reconstructAxis (c a : Nat) (lo : Nat → Table c a) (total : Table c a) : List Int :=
  (List.range (cells c (a+1))).map fun i =>
    axisRestore c a lo total (i/cells c a) ⟨i%cells c a, Nat.mod_lt _ (cells_pos c a)⟩

/-- A plan may compute its low and total components however it likes,
provided it certifies their coefficient observations. Reconstructing those
components returns exactly the existing physical signed list. -/
theorem reconstructAxis_eq (c a : Nat) (left right : List Int)
    (hl : left.length = cells c (a+1)) (hr : right.length = cells c (a+1))
    (lo : Nat → Table c a) (total : Table c a)
    (hlo : ∀ d ≤ c, lo d = axisLowProduct c a (listTable c (a+1) left) (listTable c (a+1) right) d)
    (htotal : total = convolve c a (axisTotal c a (listTable c (a+1) left))
      (axisTotal c a (listTable c (a+1) right))) :
    reconstructAxis c a lo total = listConvolve c (a+1) left right := by
  apply List.ext_getElem
  · simp [reconstructAxis, listConvolve_length, hl]
  · intro i hi hj
    have hn : i < cells c (a+1) := by simpa [reconstructAxis] using hi
    have hd : i/cells c a < c+2 := (Nat.div_lt_iff_lt_mul (cells_pos c a)).2 (by simpa [cells] using hn)
    let k : Fin (cells c a) := ⟨i%cells c a, Nat.mod_lt _ (cells_pos c a)⟩
    have hindex : i/cells c a*cells c a+k.val = i := by
      dsimp [k]
      rw [Nat.mul_comm, Nat.div_add_mod]
    let p := listTable c (a+1) left
    let q := listTable c (a+1) right
    have hrestore : axisRestore c a lo total (i/cells c a) k =
        axisRestore c a (axisLowProduct c a p q) (convolve c a (axisTotal c a p) (axisTotal c a q)) (i/cells c a) k := by
      rw [htotal]
      unfold axisRestore
      split
      · rename_i h
        rw [hlo _ h]
      · congr 1
        apply cellSum_congr
        intro d h
        rw [hlo d (by omega)]
    simp only [reconstructAxis, List.getElem_map, List.getElem_range]
    change axisRestore c a lo total (i/cells c a) k = _
    rw [hrestore, axisFactorization c a _ p q hd]
    unfold slice
    rw [hindex]
    simp only [read, hn, dite_true]
    have he := congrFun (listConvolve_correct c (a+1) left right hl hr) ⟨i,hn⟩
    change (listConvolve c (a+1) left right).getD i 0 = convolve c (a+1) p q ⟨i,hn⟩ at he
    rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rfl

#print axioms axisRestore_slice
#print axioms blockProduct
#print axioms slice_convolve
#print axioms slice_convolve_low
#print axioms axisTotal_convolve
#print axioms axisFactorization
#print axioms reconstructAxis_eq

end GIR.Algebra.OwnershipQuotient
