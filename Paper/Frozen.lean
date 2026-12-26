module

public import Paper.LockRules

/-! The printed choice of the growing side, taken literally, has a row which
does not move at all. In 14.4 a home grows on the side of its shorter arm, and
on the right in a tie. The largest left arm is one longer than the largest right
arm. So a home which is finished on the right and lacks one cell on the left has
equal arms. It chooses the right side, where it is finished, and never asks for
the last cell.

Here the clocks are arbitrary: at each step every cell may keep its state, or
record again, or be taken if the rule allows it, independently of all others. -/

@[expose] public section

namespace Gacs.Paper.Race.Lock

/-- One step with arbitrary clocks. -/
def Loose (r : Rule) (c c' : Row) : Prop :=
  ∃ bits m, Records r bits c m ∧ ∀ x,
    c' x = c x ∨ c' x = m x ∨ ∃ j, taken r c x j ∧ c' x = child r (c (x + sgn j)) j

/-- Homes side by side, finished on the right, one cell short on the left, with
correct records. -/
def Short (q : ℕ) (c : Row) : Prop :=
  Placed (printed q) (5*(q:ℤ)-1) 1 c ∧
  ∀ x, (c x).lo = -leftArm q + 1 ∧ (c x).hi = rightArm q ∧ (c x).dir = true

variable {q : ℕ} {c c' : Row}

theorem arms (even : Even q) : leftArm q - 1 = rightArm q := by
  obtain ⟨k,rfl⟩ := even
  unfold leftArm rightArm; push_cast; omega

/-- No cell can be taken, whatever the bits are. -/
theorem untouched (big : 1 ≤ q) (h : Short q c) (x : ℤ) (j : Bool) :
    ¬taken (printed q) c x j := by
  rintro ⟨⟨a,-,-,b,-⟩,ne,-⟩
  cases j
  · change (c (x + -1)).addr < rightArm q at b
    change (c (x + -1)).addr ≠ (c x).addr + -1 at ne
    have n := next (by omega) h.1 (x + -1)
    rw [show x + -1 + 1 = x by ring] at n
    change ((c (x + -1)).addr = 5*(q:ℤ)-1-1-leftArm q+1 ∧ _) ∨ _ at n
    have w : leftArm q + rightArm q + 1 = 5*(q:ℤ) := by unfold leftArm rightArm; ring
    omega
  · rw [(h.2 _).2.2] at a; exact absurd a (by decide)

theorem short_step (even : Even q) (big : 1 ≤ q) (h : Short q c)
    (g : Loose (printed q) c c') : Short q c' ∧ ∀ x, (c' x).addr = (c x).addr := by
  obtain ⟨bits,m,rec,g⟩ := g
  have v := recorded (by omega) h.1 rec
  have w : leftArm q + rightArm q + 1 = 5*(q:ℤ) := by unfold leftArm rightArm; ring
  have e := arms even
  have key (x : ℤ) : (c' x).addr = (c x).addr ∧ (c' x).lo = -leftArm q + 1 ∧
      (c' x).hi = rightArm q ∧ (c' x).dir = true := by
    rcases g x with k|k|⟨j,t,-⟩
    · rw [k]; exact ⟨rfl,h.2 x⟩
    · rw [k,v]
      refine ⟨rfl,rfl,?_,?_⟩
      · change 5*(q:ℤ)-1-1-leftArm q+1 = _; omega
      · change decide (5*(q:ℤ)-1-1-leftArm q+1 ≤ leftArm q-1) = true
        exact decide_eq_true (by omega)
    · exact absurd t (untouched big h x j)
  exact ⟨⟨fun x => by rw [(key x).1]; exact h.1 x,fun x => (key x).2⟩,fun x => (key x).1⟩

/-- **The frozen row.** With the printed choice of the side, no cell of this row
ever changes hands and no home is ever full, for all bits and all clocks. -/
theorem frozen (even : Even q) (big : 1 ≤ q) (c : ℕ → Row) (start : Short q (c 0))
    (run : ∀ i, Loose (printed q) (c i) (c (i+1))) (i : ℕ) (x : ℤ) :
    (c i x).addr = (c 0 x).addr ∧
      ¬((c i x).lo = -(printed q).L ∧ (c i x).hi = (printed q).A) := by
  have a : Short q (c i) ∧ (c i x).addr = (c 0 x).addr := by
    induction i with
    | zero => exact ⟨start,rfl⟩
    | succ i ih =>
      have k := short_step even big ih.1 (run i)
      exact ⟨k.1,(k.2 x).trans ih.2⟩
  refine ⟨a.2,fun k => ?_⟩
  have := (a.1.2 x).1
  have l : (printed q).L = leftArm q := rfl
  omega

/-- Such rows exist, and so do their histories. -/
theorem short_exists (big : 1 ≤ q) :
    ∃ c : ℕ → Row, Short q (c 0) ∧ ∀ i, Loose (printed q) (c i) (c (i+1)) := by
  let c : Row := fun x =>
    ⟨(x+leftArm q-1)%(5*(q:ℤ)-1)-leftArm q+1,-leftArm q+1,rightArm q,5*q-1,false,true⟩
  have h : Placed (printed q) (5*(q:ℤ)-1) 1 c := fun _ => rfl
  obtain ⟨m,k⟩ := records_exist (by omega) h fun _ => false
  exact ⟨fun _ => c,⟨h,fun _ => ⟨rfl,rfl,rfl⟩⟩,fun _ => ⟨_,m,k,fun _ => .inl rfl⟩⟩

end Gacs.Paper.Race.Lock
