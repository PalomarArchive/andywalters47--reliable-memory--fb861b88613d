module

public import Gacs.Paper.Control.Occupied
public import Cont.Quietly

/-! The rule of the library at a dormant cell. Arms go first at a dormant cell, growth and channel alike:
1. A dying dormant cell which a growth sender addresses from a distance other than one leaves at once (still behind the test
   `clears`), it does not wait for the timer of Grow.
2. A dying dormant cell beside a growth sender waits for it. It does not join a germ.
All other calls are as they were. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Control
open Ten (Input)
open scoped ENNReal
section
variable {s : Level} (i : Input (S s))

/-- An arm sender on side j addresses this dying dormant cell. -/
def claimed (j : Bool) := i.center.2.death.dying = true ∧ ∃ g, extRequest i j g

scoped instance (j : Bool) : Decidable (claimed i j) := by unfold claimed; infer_instance

def held' : Edit s := ⟨i.center.2.core,i.center.2.death,loaded _,0⟩

def yield (j : Bool) (e : Edit s) : Edit s :=
  if claimed i j then
    if i.adjacent j then if ∃ g, dueExt i j g then e else held' i else disappear s
  else e

def other' : Edit s := yield i false (yield i true (plainOther i))

def prefer' : Edit s :=
  if l : Seventeen.offer (read i) false then takeMember i false l
  else if r : Seventeen.offer (read i) true then takeMember i true r
  else other' i

def dormant' : Edit s :=
  if (prefer' i).kind = .vac then
    if i.center.2.death.dying = false then germStart i
    else if clears i then prefer' i
    else if strange i then germStart i else waiting i
  else prefer' i

variable {i}

/-- This is the action of the library. -/
theorem same : dormant' i = dormant i := rfl

theorem claim_live (pure : Pure i) {j : Bool} (c : claimed i j) : (i.side j).2.kind.live := by
  by_contra a
  obtain ⟨g,q⟩ := c.2
  have h := q.2.2.2.1
  change (i.side j).2.repair.wish (!j) = _ at h
  rw [pure j a] at h
  cases g <;> exact Kind.noConfusion h

theorem yield_wake (pure : Pure i) (j : Bool) {e : Edit s} (w : Wake i e) : Wake i (yield i j e) := by
  unfold yield
  split
  · rename_i c
    split
    · split
      · exact w
      · exact .hold _ (.inl rfl)
    · rename_i a
      exact .gone j (Bool.eq_false_iff.mpr a) (claim_live pure c)
  · exact w

/-- **The list of outcomes at a dormant cell is the old one**, so each fact which is read from `Wake` stays true. -/
theorem dormant_wake (pure : Pure i) : Wake i (dormant' i) := by
  have w : Wake i (prefer' i) := by
    unfold prefer'
    split
    · apply take_wake
    split
    · apply take_wake
    exact yield_wake pure false (yield_wake pure true (plain_wake i pure))
  unfold dormant'
  split
  · split
    · exact .start
    split
    · exact w
    split
    · exact .start
    exact .hold _ (.inr rfl)
  exact w

/-- **A claimed blocker off the grid of its sender leaves at the first call** at which some sender is ready. -/
theorem claimed_leaves {j : Bool} (c : claimed i j) (only : ∀ k, claimed i k → k = j) (off : i.adjacent j = false)
    (calm : ∀ k, ¬Seventeen.offer (read i) k) (ready : clears i) : dormant' i = disappear s := by
  have o : other' i = disappear s := by
    cases j
    · simp [other',yield,c,off]
    · have no : ¬claimed i false := fun h => Bool.noConfusion (only _ h)
      simp [other',yield,c,off,no]
  have p : prefer' i = disappear s := by
    unfold prefer'
    rw [dite_eq_right (calm _),dite_eq_right (calm _),o]
  unfold dormant'
  have dy : ¬i.center.2.death.dying = false := by rw [c.1]; decide
  have v : (disappear s).kind = .vac := rfl
  rw [p,ite_eq_left v,ite_eq_right dy,ite_eq_left ready]

/-- **A claimed cell on the grid of its sender waits** until the timer is due. -/
theorem claimed_waits {j : Bool} (c : claimed i j) (only : ∀ k, claimed i k → k = j) (on : i.adjacent j = true)
    (l : i.center.2.kind = .latent) (calm : ∀ k, ¬Seventeen.offer (read i) k) (early : ¬∃ g, dueExt i j g) : dormant' i = held' i := by
  have o : other' i = held' i := by
    cases j
    · simp [other',yield,c,on,early]
    · have no : ¬claimed i false := fun h => Bool.noConfusion (only _ h)
      simp [other',yield,c,on,early,no]
  have p : prefer' i = held' i := by
    unfold prefer'
    rw [dite_eq_right (calm _),dite_eq_right (calm _),o]
  unfold dormant'
  rw [p,ite_eq_right]
  exact fun h => Kind.noConfusion (l.symm.trans h)

end
end Gacs.Paper.SteadyBirth
