module

public import Gacs.Paper.S15.OldGuard

/-! Definitions 15.6–15.7 pp.149–150. The
forward order is used even for a path selected
backwards. TraceBudget isolates the counting
condition needed by 15.8(b), before proving
any existence or three-colony statement. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q r : Event} {ps qs : List Event}

def ageAt (p : Event) := (atCell A p).age

def ageStep (p q : Event) := Fourteen.offset (ageAt A p) (ageAt A q)

def ageProgress : Event → List Event → ℤ
  | _,[] => 0
  | i,j::ls => ageStep A i j + ageProgress j ls

def missed : Event → List Event → ℕ
  | _,[] => 0
  | i,j::ls => (if slowStep A i j then 0 else 1) + missed j ls

def TraceBudget (i : Event) (ls : List Event) (k : Event) :=
  Chain (link150 A) i ls k ∧ missed A i ls ≤ delta+1

def transfers (p q : Event) := parental A p q ∨ germStep A p q

/-- Both forms of parent-to-child
transfer have precisely zero age progress.
This also holds when ages would wrap at U. -/
theorem age_copy (h : transfers A p q) : ageStep A p q = 0 := by
  apply (offset_zero _ _).mpr
  exact h.elim (fun d => (parent_link A _ _ d).2.2.2.2.1)
    (fun d => (germ_data A d).2.2.2.2.1)

/-- The representative is taken on each
link before summation. A common join costs
neither another link nor another term. -/
theorem joined_age {E : Event → Event → Prop} (h : Chain E p ps q) (qs : List Event) :
    ageProgress A p (ps++qs) = ageProgress A p ps + ageProgress A q qs := by
  induction h with
  | nil => simp [ageProgress]
  | step _ _ ih => simp [ageProgress,ih,add_assoc]

/-- Joining two chain parts adds the
number of exceptional links exactly. -/
theorem joined_missed {E : Event → Event → Prop} (h : Chain E p ps q) (qs : List Event) :
    missed A p (ps++qs) = missed A p ps + missed A q qs := by
  induction h with
  | nil => simp [missed]
  | step _ _ ih => simp [missed,ih,add_assoc]

/-- A slow part costs no exceptions. -/
theorem missed_slow (h : Chain (slowStep A) p ps q) : missed A p ps = 0 := by
  induction h with
  | nil => rfl
  | step e _ ih => simp [missed,e,ih]

/-- The exceptional count never exceeds
the number of links, even without a chain. -/
theorem missed_size (p : Event) (ps : List Event) : missed A p ps ≤ ps.length := by
  induction ps generalizing p with
  | nil => exact le_rfl
  | cons q ps ih =>
    rw [missed,List.length_cons]
    have e := ih q
    split <;> omega

end
end Gacs.Paper.Fifteen
