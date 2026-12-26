module

public import Gacs.Paper.Lift21.Extend

/-! C ← 21.11. Discharge the filtration, finiteness, and allocation conditions for a schedule that is specified only on the relevant physical histories. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

open Seven (region Condition)
namespace Schedule
variable {b : Bottom} {n N : ℕ} {V : Seven.Region} {H : Set (Sample b)}
    (p : Schedule b n V N H) (i : Slot N)

def issueTime (u : Time) : Option Request → Time
  | none => u
  | some r => anchorTime r

def issueAt (f : Layout) (n : ℕ) : Option Request → Condition Request
  | none => (.killer,⟨0,0,0,0⟩)
  | some r => (.test r, future f n r.2.1 (anchorTime r))

def clock (w : Sample b) := issueTime p.limit (p.issued i w)
def sel (w : Sample b) := issueAt b.plan n (p.issued i w)
def interval : Seven.Interval := ⟨1,p.limit,zero_lt_one,p.nonzero⟩

/-- The clock includes a deterministic closeout for any unused slot. -/
theorem lies (w : Sample b) : 1 ≤ p.clock i w ∧ p.clock i w ≤ p.limit := by
  unfold clock
  cases e : p.issued i w with
  | none => exact ⟨p.nonzero,le_rfl⟩
  | some r =>
    obtain ⟨l,h⟩ := (bounds e).1
    exact ⟨l,le_trans (le_add_of_nonneg_right zero_le) h⟩

/-- At a slot's decision date its outcome as a request is already
fixed, including the empty decision at the horizon. -/
theorem determined {t : Time} {w v : Sample b} (d : p.clock i w ≤ t)
    (h : agrees p.sites t w v) : p.issued i w = p.issued i v := by
  unfold clock at d
  cases e : p.issued i w with
  | some r =>
    rw [e] at d
    exact (fixed e (h.cut d)).symm
  | none =>
    rw [e,issueTime] at d
    cases g : p.issued i v with
    | none => rfl
    | some r =>
      have l := (p.lies i v).2
      rw [clock,g,issueTime] at l
      exact e.symm.trans (fixed g (h.flip.cut (l.trans d)))

/-- The request at a date depends only on the raw prefix available
then. No knowledge of whether the path remains admissible is used. -/
theorem known (t : Time) (R : Option Request → Prop) :
    MeasurableSet[Seven.filtration (b.q+1) t]
      {w | R (p.issued i w) ∧ p.clock i w ≤ t} := by
  apply prefix_event (S := p.sites)
  rintro w v h ⟨r,d⟩
  have e := p.determined i d h
  change R (p.issued i v) ∧ issueTime p.limit (p.issued i v) ≤ t
  rw [← e]
  exact ⟨r,d⟩

/-- Unused requests have empty space-time support. -/
theorem empty (f : Layout) (k : ℕ) : region (issueAt f k none).2 = ∅ := by
  simp [region,issueAt]

/-- Actual §7 selector from the consistency of prefix records. -/
def selector : Pick b p.interval where
  atDate := p.clock i
  choose := p.sel i
  lies := p.lies i
  stop t := by simpa using p.known i t (fun _ => True)
  finite := finite_values (S := p.sites) (t := p.limit) fun w _ d =>
    congrArg (issueAt b.plan n) (p.determined i (p.lies i w).2 d)
  known D t := p.known i t fun k => issueAt b.plan n k ∈ D
  future w := by
    unfold sel clock
    cases e : p.issued i w with
    | none => rw [empty]; simp
    | some r =>
      rintro z ⟨_,l,h⟩
      exact ⟨l.le,h.trans (bounds e).1.2⟩

/-- The extension creates no new spatial expenditure. -/
theorem housed (w : Sample b) : whereSpent (p.selector i) w ⊆ V := by
  change region (issueAt b.plan n (p.issued i w)).2 ⊆ V
  cases e : p.issued i w with
  | none => rw [empty]; exact Set.empty_subset _
  | some r => exact (bounds e).2

/-- Disjointness of the extended selectors on every physical path. -/
theorem distinct (w : Sample b) (j : Slot N) (ne : i.1 ≠ j.1) :
    Disjoint (whereSpent (p.selector i) w) (whereSpent (p.selector j) w) := by
  change Disjoint (region (issueAt b.plan n (p.issued i w)).2)
    (region (issueAt b.plan n (p.issued j w)).2)
  cases a : p.issued i w with
  | none => rw [empty]; simp
  | some r =>
    cases d : p.issued j w with
    | none => rw [empty]; simp
    | some s => exact separate ne a d

/-- Empty slots consume no primary observations. -/
theorem inner_empty (f : Layout) (k : ℕ) :
    innerPart f k (issueAt f k none) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => h.2

/-- The selectors keep primary payments disjoint even inside an attempt. -/
theorem primary_distinct (w : Sample b) (j : Slot N) (ne : i ≠ j) :
    Disjoint (primary n (p.selector i) w) (primary n (p.selector j) w) := by
  change Disjoint (innerPart b.plan n (issueAt b.plan n (p.issued i w)))
    (innerPart b.plan n (issueAt b.plan n (p.issued j w)))
  cases a : p.issued i w with
  | none => rw [inner_empty]; simp
  | some r =>
    cases d : p.issued j w with
    | none => rw [inner_empty]; simp
    | some s => exact independent ne a d

/-- A partial array of stopped choices can be used directly in
the four-observation stall lemma. -/
def draws : Draws b V N where
  time _ _ := p.interval
  pick a d := p.selector (a,d)
  fits a d := p.housed (a,d)
  apart w a d j k := p.distinct (a,d) w (j,k)

/-- All four primary payments on one attempt can be multiplied. -/
theorem apart_draws : Apart n p.draws :=
  fun w a j k ne => p.primary_distinct (a,j) w (a,k) (by simp [ne])

end Schedule

end
end Gacs.Paper.Lift21
