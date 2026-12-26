module

public import Gacs.Paper.S17.FrontAge

/-! 17.2 → Backing. Look back along the actual straight ancestry to obtain the full depth used at the donor, with no timer model or earlier grant order as input. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}

namespace Rims
variable (r : Rims s)

/-- There are at least Δ further positions behind every planned
donor, on the side carrying the original shoulder. -/
theorem staffed (k : i < r.length) :
    (r.rightward = true → delta ≤ r.addr i ∧ r.addr i < r.R) ∧
    (r.rightward = false → r.L ≤ r.addr i ∧ r.addr i + delta < s.Q) := by
  have left := r.motion k
  have low := r.donor.2.2
  have high := (stages s).1
  have size : delta = 21 := rfl
  unfold center at low
  constructor
  · intro e
    have width := r.ends
    have j := e
    simp [rightward] at j
    unfold center at j
    simp [addr,e,sign] at left ⊢
    omega
  intro e
  have far := (low.2 e).2
  simp [addr,e,sign] at left ⊢
  omega

/-- Follow the rear of a fixed donor k more addresses in the same
direction, independently of when the last grant arrived. -/
def behind (i k : ℕ) := if r.rightward then r.addr i - k else r.addr i + k

/-- Every index of the backing test lies within the actual colony. -/
theorem enough (k : i < r.length) {l : ℕ} (short : l ≤ delta) : r.behind i l < s.Q := by
  have time := r.staffed k
  have tip := r.on_grid k
  unfold behind
  split
  · omega
  · rename_i w
    have y := (time.2 (Bool.eq_false_iff.mpr w)).2
    omega

/-- Unless the last watched member is the colony end on the rear side, the row
continues one more position inside the colony. -/
theorem beyond (k : i < r.length)
    (inner : (r.behind i delta:ℤ) ≠ endAddr s (!r.rightward)) :
    r.behind i (delta+1) < s.Q ∧ (r.rightward = true → delta+1 ≤ r.addr i) := by
  have time := r.staffed k
  have tip := r.on_grid k
  unfold behind at inner ⊢
  cases dir : r.rightward
  · have y := (time.2 dir).2
    simp only [dir,Bool.false_eq_true,ite_false,Bool.not_false,endAddr,ite_true] at inner ⊢
    refine ⟨?_,fun h => h.elim⟩
    omega
  · have y := (time.1 dir).1
    simp only [dir,ite_true,Bool.not_true,endAddr,Bool.false_eq_true,ite_false] at inner ⊢
    refine ⟨?_,fun _ => ?_⟩ <;> omega

end Rims

namespace OldRow
variable (h : OldRow A o rim a) (r : RepairInterval A (rimSpace A o) a t)
    (turn : i < rim.length) (ab : a ≤ b) (bt : b ≤ t)
include h r turn ab bt

/-- The rooted line at a donor reaches the old shoulder. It can be followed as far
as the positions stay inside the colony. All the states in this calculation are taken
at a single date. -/
theorem lineage_gen (z : RimRoot A (rimSpace A o) a b (!rim.rightward) (rim.point A o i))
    {l : ℕ} (fits : rim.behind i (l+1) < s.Q) (deep : rim.rightward = true → l+1 ≤ rim.addr i) :
    let y := baseAt A o (rim.behind i l)
    let w := baseAt A o (rim.behind i (l+1))
    member A y b ∧ member A w b ∧ near A y (!rim.rightward) = w ∧
      Gap15.neighborsAt A y (!rim.rightward) b := by
  have left := rim.staffed turn
  have top := rim.on_grid turn
  cases dir : rim.rightward
  · obtain ⟨low,end₀⟩ := left.2 dir
    simp only [Rims.behind,dir,Bool.false_eq_true,ite_false] at fits
    rw [dir] at z
    have path := h.rightward r ab bt (i:=rim.addr i) low z
    simp only [Rims.behind,dir,Bool.false_eq_true,ite_false,Bool.not_false]
    have pair := path (rim.addr i+l) (by omega) (by omega)
    refine ⟨?_,pair.1,?_,?_⟩
    · cases l with
      | zero => exact z.on.2
      | succ k => exact (path (rim.addr i+k) (by omega) (by omega)).1
    · rw [forward_site,Nat.add_assoc]
    unfold Gap15.neighborsAt
    rw [forward_site]
    exact pair.2
  obtain ⟨low,end₀⟩ := left.1 dir
  have deep := deep dir
  rw [dir] at z
  have path := h.leftward r ab bt (i:=rim.addr i) end₀ z
  let j := rim.addr i-(l+1)
  have rel : rim.addr i-l = j+1 := by unfold j; omega
  have pair := path j (by unfold j; omega)
  simp only [Rims.behind,dir,ite_true,Bool.not_true,rel]
  refine ⟨?_,pair.1,prior_site _ _ _,?_⟩
  · by_cases hi : j+1 = rim.addr i
    · rw [hi]; exact z.on.2
    exact (path (j+1) (by omega)).1
  unfold Gap15.neighborsAt
  rw [prior_site]
  exact Thirteen.swap _ _ _ pair.2

/-- The rooted line at a donor reaches the old shoulder and is long
enough to read a complete physical depth. All the states in this
calculation are taken at a single date. -/
theorem lineage (z : RimRoot A (rimSpace A o) a b (!rim.rightward) (rim.point A o i))
    {l : ℕ} (limit : l < delta) :
    let y := baseAt A o (rim.behind i l)
    let w := baseAt A o (rim.behind i (l+1))
    member A y b ∧ member A w b ∧ near A y (!rim.rightward) = w ∧
      Gap15.neighborsAt A y (!rim.rightward) b :=
  h.lineage_gen r turn ab bt z (rim.enough turn (Nat.succ_le_of_lt limit))
    (fun dir => by have := ((rim.staffed turn).1 dir).1; omega)

end OldRow

end
end Gacs.Paper.Seventeen
