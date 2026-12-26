module

public import Race.Fine

/-! §21.11. Predictable partial schedules with any finite or infinite set of rounds and any number
of coins in each: the project's `Extend` and `Select`, copied by `makemany.py` with these parameters. -/

@[expose] public section

namespace Gacs.Paper.Lift21.Many
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable {ι : Type}
abbrev Slot (M : ι → ℕ) := (i : ι) × Fin (M i)

/-- A partial schedule describes only the contests where a price
will be used. It may refer to an arbitrary set H, but each actual
choice must already be fixed on H by its own raw prefix. -/
structure Schedule (b : Bottom) (n : ℕ) (V : Seven.Region) (M : ι → ℕ)
    (H : Set (Sample b)) where
  sites : Finset ℤ
  limit : Time
  nonzero : 1 ≤ limit
  ask : Sample b → Slot M → Option Request
  window : ∀ w ∈ H, ∀ i r, ask w i = some r →
    1 ≤ anchorTime r ∧ anchorTime r + 3*upper b.plan.R n ≤ limit
  inside : ∀ w ∈ H, ∀ i r, ask w i = some r → exposure b.plan n r ⊆ V
  localChoice : ∀ w ∈ H, ∀ i r, ask w i = some r → ∀ v ∈ H,
    agrees sites (anchorTime r) w v → ask v i = some r
  apart : ∀ w ∈ H, ∀ i j, i.1 ≠ j.1 → ∀ r s, ask w i = some r → ask w j = some s →
    Disjoint (exposure b.plan n r) (exposure b.plan n s)
  narrow : ∀ w ∈ H, ∀ i j, i ≠ j → ∀ r s, ask w i = some r → ask w j = some s →
    Disjoint (atSite b.plan n r.2.1 r.2.2) (atSite b.plan n s.2.1 s.2.2)

namespace Schedule
variable {b : Bottom} {n : ℕ} {M : ι → ℕ} {V : Seven.Region} {H : Set (Sample b)}
    (p : Schedule b n V M H) (i : Slot M)

def eligible (w : Sample b) (r : Request) :=
  ∃ v ∈ H, p.ask v i = some r ∧ agrees p.sites (anchorTime r) v w

def issued (w : Sample b) : Option Request :=
  if h : ∃ r, p.eligible i w r then some h.choose else none

variable {p i} {j : Slot M} {w v : Sample b} {r s : Request}

/-- If two windows have admissible continuations on the same path,
the later continuation already contains the earlier choice. -/
theorem coexist (a : p.eligible i w r) (d : p.eligible j w s)
    (l : anchorTime r ≤ anchorTime s) :
    ∃ z ∈ H, p.ask z i = some r ∧ p.ask z j = some s := by
  obtain ⟨x,h,e,q⟩ := a
  obtain ⟨y,k,g,t⟩ := d
  exact ⟨y,k,p.localChoice x h i r e y k (q.join ((t.cut l).flip)),g⟩

/-- There can be only one choice for a slot on a given path. -/
theorem unique (a : p.eligible i w r) (d : p.eligible i w s) : r = s := by
  rcases le_total (anchorTime r) (anchorTime s) with k|k
  · obtain ⟨_,_,u,e⟩ := coexist a d k
    exact Option.some.inj (u.symm.trans e)
  · obtain ⟨_,_,u,e⟩ := coexist d a k
    exact Option.some.inj (e.symm.trans u)

/-- Every eligible choice is issued, and no other choice is issued. -/
theorem issued_iff : p.issued i w = some r ↔ p.eligible i w r := by
  unfold issued
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,fun d =>
      congrArg some (unique h.choose_spec d)⟩
  · rename_i h
    exact ⟨by simp,fun e => False.elim (h ⟨r,e⟩)⟩

/-- Issuing a request depends only on available observations at its anchor. -/
theorem fixed (e : p.issued i w = some r)
    (h : agrees p.sites (anchorTime r) w v) : p.issued i v = some r := by
  obtain ⟨z,k,t,g⟩ := issued_iff.mp e
  exact issued_iff.mpr ⟨z,k,t,g.join h⟩

/-- The original decisions, including skipped slots, are preserved. -/
theorem preserved (p : Schedule b n V M H) (i : Slot M) (g : w ∈ H) :
    p.issued i w = p.ask w i := by
  cases e : p.issued i w with
  | some r =>
    obtain ⟨z,k,t,h⟩ := issued_iff.mp e
    exact (p.localChoice z k i r t w g h).symm
  | none =>
    cases a : p.ask w i with
    | none => rfl
    | some r => exact e.symm.trans (issued_iff.mpr ⟨w,g,a,fun _ _ _ _ => rfl⟩)

/-- A dirty continuation can combine two decisions only if one
clean path also contains both. Thus disjointness survives extension. -/
theorem separate (ne : i.1 ≠ j.1) (a : p.issued i w = some r)
    (d : p.issued j w = some s) :
    Disjoint (exposure b.plan n r) (exposure b.plan n s) := by
  rcases le_total (anchorTime r) (anchorTime s) with k|k
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp a) (issued_iff.mp d) k
    exact p.apart z g i j ne r s u e
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp d) (issued_iff.mp a) k
    exact p.apart z g i j ne r s e u

/-- The same continuation argument separates the primary observations. -/
theorem independent (ne : i ≠ j) (a : p.issued i w = some r)
    (d : p.issued j w = some s) :
    Disjoint (atSite b.plan n r.2.1 r.2.2) (atSite b.plan n s.2.1 s.2.2) := by
  rcases le_total (anchorTime r) (anchorTime s) with k|k
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp a) (issued_iff.mp d) k
    exact p.narrow z g i j ne r s u e
  · obtain ⟨z,g,u,e⟩ := coexist (issued_iff.mp d) (issued_iff.mp a) k
    exact p.narrow z g i j ne r s e u

/-- A real request respects the deterministic interval and the entire
spatial strip, even on paths outside the original domain. -/
theorem bounds (a : p.issued i w = some r) :
    (1 ≤ anchorTime r ∧ anchorTime r+3*upper b.plan.R n ≤ p.limit) ∧
      exposure b.plan n r ⊆ V := by
  obtain ⟨z,g,h,_⟩ := issued_iff.mp a
  exact ⟨p.window z g i r h,p.inside z g i r h⟩

end Schedule

open Seven (region Condition)
namespace Schedule
variable {b : Bottom} {n : ℕ} {M : ι → ℕ} {V : Seven.Region} {H : Set (Sample b)}
    (p : Schedule b n V M H) (i : Slot M)

def clock (w : Sample b) := Lift21.Schedule.issueTime p.limit (p.issued i w)
def sel (w : Sample b) := Lift21.Schedule.issueAt b.plan n (p.issued i w)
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
    rw [e,Lift21.Schedule.issueTime] at d
    cases g : p.issued i v with
    | none => rfl
    | some r =>
      have l := (p.lies i v).2
      rw [clock,g,Lift21.Schedule.issueTime] at l
      exact e.symm.trans (fixed g (h.flip.cut (l.trans d)))

/-- The request at a date depends only on the raw prefix available
then. No knowledge of whether the path remains admissible is used. -/
theorem known (t : Time) (R : Option Request → Prop) :
    MeasurableSet[Seven.filtration (b.q+1) t]
      {w | R (p.issued i w) ∧ p.clock i w ≤ t} := by
  apply prefix_event (S := p.sites)
  rintro w v h ⟨r,d⟩
  have e := p.determined i d h
  change R (p.issued i v) ∧ Lift21.Schedule.issueTime p.limit (p.issued i v) ≤ t
  rw [← e]
  exact ⟨r,d⟩

/-- Actual §7 selector from the consistency of prefix records. -/
def selector : Pick b p.interval where
  atDate := p.clock i
  choose := p.sel i
  lies := p.lies i
  stop t := by simpa using p.known i t (fun _ => True)
  finite := finite_values (S := p.sites) (t := p.limit) fun w _ d =>
    congrArg (Lift21.Schedule.issueAt b.plan n) (p.determined i (p.lies i w).2 d)
  known D t := p.known i t fun k => Lift21.Schedule.issueAt b.plan n k ∈ D
  future w := by
    unfold sel clock
    cases e : p.issued i w with
    | none => rw [Lift21.Schedule.empty]; simp
    | some r =>
      rintro z ⟨_,l,h⟩
      exact ⟨l.le,h.trans (bounds e).1.2⟩

/-- The extension creates no new spatial expenditure. -/
theorem housed (w : Sample b) : whereSpent (p.selector i) w ⊆ V := by
  change region (Lift21.Schedule.issueAt b.plan n (p.issued i w)).2 ⊆ V
  cases e : p.issued i w with
  | none => rw [Lift21.Schedule.empty]; exact Set.empty_subset _
  | some r => exact (bounds e).2

/-- Disjointness of the extended selectors on every physical path. -/
theorem distinct (w : Sample b) (j : Slot M) (ne : i.1 ≠ j.1) :
    Disjoint (whereSpent (p.selector i) w) (whereSpent (p.selector j) w) := by
  change Disjoint (region (Lift21.Schedule.issueAt b.plan n (p.issued i w)).2)
    (region (Lift21.Schedule.issueAt b.plan n (p.issued j w)).2)
  cases a : p.issued i w with
  | none => rw [Lift21.Schedule.empty]; simp
  | some r =>
    cases d : p.issued j w with
    | none => rw [Lift21.Schedule.empty]; simp
    | some s => exact separate ne a d

/-- The selectors keep primary payments disjoint even inside an attempt. -/
theorem primary_distinct (w : Sample b) (j : Slot M) (ne : i ≠ j) :
    Disjoint (primary n (p.selector i) w) (primary n (p.selector j) w) := by
  change Disjoint (innerPart b.plan n (Lift21.Schedule.issueAt b.plan n (p.issued i w)))
    (innerPart b.plan n (Lift21.Schedule.issueAt b.plan n (p.issued j w)))
  cases a : p.issued i w with
  | none => rw [Lift21.Schedule.inner_empty]; simp
  | some r =>
    cases d : p.issued j w with
    | none => rw [Lift21.Schedule.inner_empty]; simp
    | some s => exact independent ne a d

end Schedule

end
end Gacs.Paper.Lift21.Many
#print axioms Gacs.Paper.Lift21.Many.Schedule.primary_distinct
