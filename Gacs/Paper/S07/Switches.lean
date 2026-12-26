module

public import Gacs.Paper.S07.Marked
public import Gacs.Paper.S04.Media

/-! Definitions 7.18–7.19. Gács's switches are changes of state,
so a failed attempted update may leave the next switch later
than the next grid point. Keep the actual real switching dates. -/

@[expose] public section

namespace Gacs.Paper.Seven

open MeasureTheory ProbabilityTheory
open Gacs.Strong (Word Triple Table Path Past Runs line localRow rowLaw Row mapLaw)
open scoped ENNReal Classical
noncomputable section


variable {S : Type} {h : History ℤ S} {x : ℤ} {a u v u' v' : Time}

def dwellLower (z : Vacancy S) (h : History ℤ S) (l : Time) :=
  0 < l ∧ ∀ x s u v, dwell z h x s u v → u+l ≤ v

def nextSwitch (h : History ℤ S) (x : ℤ) (a u : Time) :=
  a < u ∧ switch h x u ∧ ∀ t, a < t → switch h x t → u ≤ t

def firstSwitch (h : History ℤ S) (x : ℤ) (a u : Time) :=
  if a = 0 then u = 0 else nextSwitch h x a u

def pairAt (h : History ℤ S) (x : ℤ) (a u v : Time) :=
  firstSwitch h x a u ∧ nextSwitch h x u v

/-- With the special convention at a = 0, the first recorded
date is always a switching date. -/
theorem first_is_switch (l : firstSwitch h x a u) : switch h x u := by
  unfold firstSwitch at l
  split at l
  · exact Or.inl l
  · exact l.2.1

/-- A next switching time is unique whenever it exists. -/
theorem next_unique (b : nextSwitch h x a u) (c : nextSwitch h x a u') : u = u' :=
  le_antisymm (b.2.2 _ c.1 c.2.1) (c.2.2 _ b.1 b.2.1)

/-- Definition 7.19 specifies at most one pair of dates. -/
theorem pair_unique (b : pairAt h x a u v) (c : pairAt h x a u' v') : u = u' ∧ v = v' := by
  have eq : u = u' := by
    have l := b.1
    have r := c.1
    unfold firstSwitch at l r
    split at l <;> rename_i e
    · rw [ite_eq_left e] at r
      exact l.trans r.symm
    · rw [ite_eq_right e] at r
      exact next_unique l r
  subst u'
  exact ⟨rfl,next_unique b.2 c.2⟩

variable (w : Rows ℤ S)

/-- A positive grid date is a switching time exactly when
the update has changed the letter at that site. -/
theorem grid_switch (x : ℤ) (n : ℕ) :
    switch (hold w) x (n+1) ↔ w (n+1) x ≠ w n x := by
  have e : hold w x (n+1) = w (n+1) x := by
    rw [← Nat.cast_succ,hold,Nat.floor_natCast]
  constructor
  · rintro (a | ⟨s,b,ne⟩)
    · exact False.elim ((show 0 < (n:Time)+1 by positivity).ne' a)
    · rw [e,left_unique b (predecessor w x n)] at ne
      exact ne
  · exact fun ne => Or.inr ⟨_,predecessor w x n,by rwa [e]⟩

/-- Any switching date strictly after a must be at least
the next integer after a. -/
theorem next_grid (s : switch (hold w) x u) (l : a < u) : (⌊a⌋₊:Time)+1 ≤ u := by
  obtain ⟨n,rfl⟩ := switches_integer (held_discrete _) s
  rw [← Nat.cast_succ,Nat.cast_le]
  exact (Nat.floor_lt zero_le).mpr l

/-- Two distinct switching dates of a held history differ
by at least one unit, with no condition on the rule. -/
theorem grid_gap (s : switch (hold w) x u) (t : switch (hold w) x v) (lt : u < v) :
    u+1 ≤ v := by
  have b := next_grid w t lt
  obtain ⟨n,rfl⟩ := switches_integer (held_discrete _) s
  rwa [Nat.floor_natCast] at b

/-- A held history meets Definition 7.18’s lower bound for every
positive duration at most one. -/
theorem grid_dwell (z : Vacancy S) {l : Time} (p : 0 < l) (e : l ≤ 1) :
    dwellLower z (hold w) l := by
  refine ⟨p,?_⟩
  rintro x s u v ⟨_,lt,a,b,_⟩
  exact (add_le_add_right e u).trans (grid_gap w a b lt)

/-- A changed letter at the first attempted update after a
gives exactly the next switching date, even for noninteger a. -/
theorem immediate (ch : w (⌊a⌋₊+1) x ≠ w ⌊a⌋₊ x) :
    nextSwitch (hold w) x a (⌊a⌋₊+1) :=
  ⟨Nat.lt_floor_add_one _,(grid_switch w x _).mpr ch,fun _ l s => next_grid w s l⟩

def attempt (a : Time) := if a = 0 then 0 else ⌊a⌋₊+1

/-- If both intended grid updates change the state, the date
pair of Definition 7.19 consists of two consecutive integers.
At the origin the convention is the pair zero and one. -/
theorem grid_pair (first : a ≠ 0 → w (⌊a⌋₊+1) x ≠ w ⌊a⌋₊ x)
    (second : w (attempt a+1) x ≠ w (attempt a) x) :
    pairAt (hold w) x a (attempt a) (attempt a+1) := by
  constructor
  · by_cases e : a = 0
    · simp [attempt,firstSwitch,e]
    · simpa only [firstSwitch,attempt,ite_eq_right e,Nat.cast_succ] using
        immediate w (a := a) (first e)
  · have eq : ⌊(attempt a:Time)⌋₊ = attempt a := Nat.floor_natCast _
    simpa only [eq] using immediate w (a := (attempt a:Time)) (x := x) (by rwa [eq])

end
end Gacs.Paper.Seven
