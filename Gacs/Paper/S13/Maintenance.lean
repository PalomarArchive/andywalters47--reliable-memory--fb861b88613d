module

public import Gacs.Paper.S12.Window

/-! D13.1–13.3. The four fields are specified concretely
in the last lines of Algorithm 19.7. Creating is a different
field of the represented cell. -/

@[expose] public section

namespace Gacs.Paper.Thirteen

open MeasureTheory Twelve
open scoped Classical ENNReal
noncomputable section

inductive Local
  | doom | grow (j : Bool) | commands
  deriving DecidableEq, Fintype

variable (s : Level)

def updates (f : Local) : Finset ℕ :=
  if f = .doom then {s.process} else {0,s.process}

def gap (a b : ℕ) := (a-b)+(b-a)

def stableFor (f : Local) (n : ℕ) :=
  ∀ a ∈ updates s f, delta ≤ gap n a

def stable (n : ℕ) :=
  (∀ f, stableFor s f n) ∧ delta ≤ gap n 0 ∧
    delta ≤ gap n s.compute ∧ delta ≤ gap n s.stop

def guardDates : Finset ℕ := {0,s.compute,s.process,s.stop}

/-- Stability in Definition 13.1 must exclude the two
extra boundaries compute-start and grow-end as well as
the actual update dates of the four fields. -/
theorem stable_iff (n : ℕ) :
    stable s n ↔ ∀ a ∈ guardDates s, delta ≤ gap n a := by
  constructor
  · rintro ⟨f,h,k,m⟩ a e
    simp only [guardDates,Finset.mem_insert,Finset.mem_singleton] at e
    rcases e with rfl|rfl|rfl|rfl
    · exact h
    · exact k
    · exact f .doom s.process (by simp [updates])
    · exact m
  · intro h
    refine ⟨?_,h 0 (by simp [guardDates]),h s.compute (by simp [guardDates]),
      h s.stop (by simp [guardDates])⟩
    intro f a e
    apply h
    cases f <;> simp [updates] at e <;> simp [guardDates,e] <;> tauto

/-- Every unstable age lies in one of four intervals
each containing fewer than twice Δ integer dates. -/
theorem unstable {n : ℕ} (h : ¬ stable s n) :
    ∃ a ∈ guardDates s, n ∈ Set.Ico (a-(delta-1)) (a+delta) ∧
      a+delta - (a-(delta-1)) < 2*delta := by
  rw [stable_iff] at h
  push Not at h
  obtain ⟨a,e,d⟩ := h
  refine ⟨a,e,?_⟩
  simp only [gap,delta] at d
  simp only [delta,Set.mem_Ico]
  omega

/-- It is possible for every locally maintained field
to be stable and for the work period still to be unstable. -/
theorem extra_date :
    (∀ f, stableFor s f s.compute) ∧ ¬ stable s s.compute := by
  have q := (stages s).1
  have k := s.plan.positive
  have r := s.plan.large
  have p : 0 < s.next.P := (Eleven.lengths s.plan (s.n+1)).2.2.1
  have c : 210 ≤ s.compute := by
    unfold Level.compute
    exact le_trans q (Nat.le_mul_of_pos_left _ (by positivity))
  constructor
  · intro f a e
    have : a = 0 ∨ a = s.process := by
      cases f <;> simp [updates] at e <;> tauto
    simp only [Level.process] at this
    unfold delta gap
    unfold Level.compute at *
    omega
  · intro h
    have := h.2.2.1
    simp [gap,delta] at this

abbrev Depth := ↥(Set.Icc 1 healSpan)

def count (n : ℕ) : Depth :=
  ⟨min healSpan (max 1 n),by unfold healSpan delta; rw [Set.mem_Icc]; omega⟩

/-- The recursion in Algorithm 13.1 starts at one and
increments at most to the printed cap, even for the
field-specific form. -/
theorem bounded_count (n : ℕ) :
    1 ≤ (count n).val ∧ (count n).val ≤ healSpan ∧
    ((count n).val = healSpan ↔ healSpan ≤ n) := by
  simp only [count,healSpan,delta]; omega

structure Track (α : Type) where
  field : α
  seen : Bool → Depth
  deriving Fintype

variable {s} {α : Type} (x : Track α) (y : Bool → Track α)
  (inside : Bool → Prop) (ready : Prop)

def watch (openLink : Prop) (far : Depth) : Depth :=
  if openLink then count (far.val+1) else count 1

def watchField (j : Bool) : Depth :=
  watch (inside j ∧ x.field = (y j).field) ((y j).seen j)

def printedGuard (j : Bool) :=
  ready ∧ (x.seen j).val = healSpan ∧ (x.seen (!j)).val < healSpan

def printed : Track α :=
  ⟨if printedGuard x ready false then (y false).field
   else if printedGuard x ready true then (y true).field
   else x.field, watchField x y inside⟩

/-- The two original writes cannot conflict. -/
theorem printed_unique : ¬(printedGuard x ready false ∧ printedGuard x ready true) := by
  simp only [printedGuard,Bool.not_false,Bool.not_true]
  omega

/-- If the depth counters report the local recurrence
correctly, the printed maintenance rule makes no change
whatsoever, independently of age. -/
theorem printed_fixed (correct : ∀ j, x.seen j = watchField x y inside j) :
    printed x y inside ready = x := by
  have e : ∀ j, printedGuard x ready j → (y j).field = x.field := by
    intro j h
    have m := h.2.1
    rw [correct] at m
    unfold watchField watch at m
    split at m
    · rename_i k; exact k.2.symm
    · simp [count,healSpan,delta] at m
  have w := funext correct
  unfold printed
  rw [← w]
  split
  · rw [e _ (by assumption)]
  · split
    · rw [e _ (by assumption)]
    · rfl

end
end Gacs.Paper.Thirteen
