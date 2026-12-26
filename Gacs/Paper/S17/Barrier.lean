module

public import Gacs.Paper.S17.Pause
public import Gacs.Paper.S20.March

/-! Lemma 17.2(4). Protect the limiting ages used by the two
synchronizing shoulders. A site on a saturated slope does not
have an immediately due timer when its neighbour changes. The
previous source must already have held, or the preceding step
was a full March advance. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Ten (Input)
variable {s : Level} {x y : Cell s} {j : Bool} {a b : ℤ}

/-- When a true old front is lower by one unit of height, an
increment breaks its current link, including at the wrap. -/
theorem blocked (u : Input (Cell s)) (e : u.center = x) (q : u.side j = y)
    (adj : u.adjacent j) (d : Matched x y j) (p : represents x a)
    (f : represents y b) (k : height x a = height y b + 1) :
    ¬mayMarch u := by
  intro z
  have t := adjacent d p f (Or.inl k)
  have m : u.center.age.val < s.U-1 := z.2.1
  rw [e] at m
  have h := z.2.2 j adj (by rw [e,q]; exact t)
  rw [e,q] at h
  have h := h.resolve_right (fun allow => allow.2.2.1 d.that.1)
  have a' : represents (plus x) (a+1) := by
    unfold represents at p ⊢
    rw [Int.cast_add,p,Int.cast_one,(plus_age m).1,Nat.cast_add,Nat.cast_one]
  have g : Matched (plus x) y j := ⟨d.this,d.that,d.next,d.fit⟩
  have l := neighbours d
  have u₀ : 10 < s.U := by have := stages s; unfold Level.U; omega
  unfold height at k
  have k' := joined_height g a' f (by omega) (by omega) h
  unfold height at k'
  change 2*(a+1) + centerDist x = _ ∨ _ = 2*(a+1) + centerDist x + 1 at k'
  omega

/-- Immediately before the disturbance, an unchanged saturated
member either had the same blocking neighbour at its previous
read or acquired saturation by incrementing. Both cases
leave the hold interval on the counter. -/
theorem rear_timer (u : Input (Cell s)) (w : Counter p₁)
    (adj : u.adjacent j) (d : Matched u.center (u.side j) j)
    (p : represents u.center a) (q : represents (u.side j) b)
    (e : siblings u.center (u.side j) j)
    (l : |2*(b-a)| < s.U)
    (saturated : (march u w).1 = u.center → height (u.side j) b < height u.center a) :
    pause ≤ (resumed u w).val := by
  by_cases k : (march u w).1 = u.center
  · have r := joined_height d p q (abs_lt.mp l).1 (abs_lt.mp l).2.le e
    exact (bypass u w (blocked u rfl rfl adj d p q (by have := saturated k; omega))).2
  rw [spaced u w k]
  decide

structure PreMark (s : Level) where
  n : ℕ
  seen : ℕ → Input (Cell s)
  count : ℕ → Counter p₁
  lifted : ℕ → ℤ
  fit : ∀ i, i ≤ n → represents (seen i).center (lifted i)
  clock : ∀ i, i < n → count (i+1) = resumed (seen i) (count i)
  old : ∀ i, i < n → (seen (i+1)).center.addr = (seen i).center.addr
  read : ∀ i, i < n → (seen (i+1)).center.age = (march (seen i) (count i)).1.age
  time : ∀ i, i < n → lifted (i+1) = lifted i +
    Fourteen.offset (seen i).center.age (seen (i+1)).center.age

variable (r : PreMark s)

def before (i : ℕ) := height (r.seen i).center (r.lifted i)

/-- On an initial interval using the actual March writer, each
height is constant or increases by exactly two. A change
reloads the full timer. -/
theorem pre_step {i : ℕ} (m : i < r.n) :
    before r (i+1) = before r i ∨
    (before r (i+1) = before r i + 2 ∧ (r.count (i+1)).val = p₁) := by
  have a := Fifteen.march_amount (r.seen i) (r.count i)
  dsimp only at a
  have d : before r (i+1) = before r i + 2 *
      Fourteen.offset (r.seen i).center.age (march (r.seen i) (r.count i)).1.age := by
    unfold before height centerDist
    rw [r.old i m,r.time i m,r.read i m]
    ring
  by_cases l : (march (r.seen i) (r.count i)).1 = (r.seen i).center
  · left
    simpa only [l,(offset_zero _ _).mpr rfl,mul_zero,add_zero] using d
  have h := ((Thirteen.moves _ _).mp l).2.2.1
  have k : (march (r.seen i) (r.count i)).1 = plus (r.seen i).center := by
    unfold march
    split
    · rfl
    rename_i e
    have z := (Thirteen.moves _ _).mp l
    exact False.elim (e ⟨(fires _).mpr z.1,z.2⟩)
  right
  refine ⟨?_,?_⟩
  · rw [a.1,k,(plus_age h).1] at d
    omega
  rw [r.clock i m,spaced _ _ l]
  rfl

end
end Gacs.Paper.Seventeen
