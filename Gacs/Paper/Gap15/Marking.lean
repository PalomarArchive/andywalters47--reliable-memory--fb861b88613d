module

public import Gacs.Paper.S15.Service

/-! G → 17.2 and the 15.12 account. First exposed mark and the blocked-member exception on the path to §17.2. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

/-- The delay in 14.22(1) covers the Purge and Heal.passive calls
in 17.2. The separate Die(p₂) in Algorithm 15.1 is unchanged. -/
def markDelay : ℕ := 3200000

variable {s : Level} (u : Ten.Input (Repair s)) (w : Counter markDelay)

/-- The proposed §17.2 priority applies only to a member
already ineligible to donate under 14.20. Its effect is
restricted to the exposed branch of the local control. -/
def exhausted (x : Repair s) :=
  x.kind = .member ∧
    (x.healing.val = healSpan ∨ (x.doomed = true ∧ s.U-2*s.Q < x.age.val))

def due := w.val = 1 ∨ exhausted u.center

/-- A higher load whose holder has not announced its death. -/
def higherLive := ∃ j, ¬endPort u.center j ∧ u.center.healing.val < (u.side j).healing.val ∧
  (u.side j).dying.self = false

/-- The mark control treats a covered call like an exposed one when every higher
load it sees belongs to a dying neighbor. -/
def unsettled := anyExposed u ∨ (Fourteen.higher u ∧ ¬higherLive u)

/-- §14.22(2). A live higher donor can give priority to a positive load.
At zero the slow timer must have reached the cutoff first. -/
def quickMark := higherLive u ∧ (0 < u.center.healing.val ∨ w.val ≤ 1650000)

/-- The physical test for spending a call. The geometric obstruction
unsettled is sufficient for this test, even with no timer information. -/
def slowMark := anyExposed u ∨ (Fourteen.higher u ∧ ¬quickMark u w)

variable {u} in
theorem unsettled.slow (h : unsettled u) : slowMark u w :=
  h.imp id fun g => ⟨g.1,fun q => g.2 q.1⟩

def repairControl : Reach × Bool × Counter markDelay :=
  let step := waitStep (decide (slowMark u w)) w
  if slowMark u w then
    (u.center.healing,u.center.decaying || (step.1 || decide (exhausted u.center)),step.2)
  else if Fourteen.higher u then
    (u.center.healing,true,step.2)
  else (0,false,step.2)

variable {u} in
theorem higherLive.higher (h : higherLive u) : Fourteen.higher u := by
  obtain ⟨j,e,l,_⟩ := h
  exact ⟨j,e,l⟩

/-- An unsettled call can raise the flag when due or at an exhausted member.
It preserves a flag which was already set. -/
theorem dim_mark (h : slowMark u w) :
    (repairControl u w).1 = u.center.healing ∧
    ((repairControl u w).2.1 = true ↔ u.center.decaying = true ∨ due u w) ∧
    (repairControl u w).2.2 = (waitStep true w).2 := by
  simp [repairControl,h,fires,due]

/-- The exposed branch can raise the flag on a due call or at an exhausted member.
It preserves a flag which was already set. -/
theorem slow_mark (h : anyExposed u) :
    (repairControl u w).1 = u.center.healing ∧
    ((repairControl u w).2.1 = true ↔ u.center.decaying = true ∨ due u w) ∧
    (repairControl u w).2.2 = (waitStep true w).2 := dim_mark u w (.inl h)

/-- An eligible higher observation with no current exposure sets the flag
immediately. The slow timer need not have run. -/
theorem fast_mark (m : ¬anyExposed u) (h : quickMark u w) :
    repairControl u w = (u.center.healing,true,loaded markDelay) := by
  have g : ¬slowMark u w := fun k => k.elim m (fun k => k.2 h)
  simp [repairControl,g,h.1.higher,waitStep]

/-- The absence of both guards clears the status in one call. -/
theorem clear_mark (m : ¬anyExposed u) (h : ¬Fourteen.higher u) :
    repairControl u w = (0,false,loaded markDelay) := by
  have g : ¬slowMark u w := fun k => k.elim m (fun k => h k.1)
  simp [repairControl,g,h,waitStep]

/-- An exposed call or a higher load never changes the load. -/
theorem load_mark (h : anyExposed u ∨ Fourteen.higher u) :
    (repairControl u w).1 = u.center.healing := by
  by_cases g : slowMark u w
  · exact (dim_mark u w g).1
  have t : Fourteen.higher u := h.resolve_left (fun k => g (.inl k))
  simp [repairControl,g,t]

/-- An exposed call or a higher load keeps an old mark. -/
theorem keep_mark (h : anyExposed u ∨ Fourteen.higher u) (old : u.center.decaying = true) :
    (repairControl u w).2.1 = true := by
  by_cases g : slowMark u w
  · exact (dim_mark u w g).2.1.mpr (.inl old)
  have t : Fourteen.higher u := h.resolve_left (fun k => g (.inl k))
  simp [repairControl,g,t]

/-- A fresh delay on an exposed, unmarked, eligible cell cannot end before
the designated opportunity, even on an uninterrupted run. -/
theorem before_mark (k : ℕ) (l : k+1 < markDelay)
    (p : anyExposed u) (e : u.center.decaying = false) (eligible : ¬exhausted u.center) :
    (repairControl u (continuous markDelay k)).2 =
      (false,continuous markDelay (k+1)) := by
  have t := countdown (Nat.lt_of_succ_lt l)
  have v : (continuous markDelay k).val ≠ 1 := by omega
  have g : slowMark u (continuous markDelay k) := .inl p
  simp [repairControl,g,e,continuous,eligible]
  exact Prod.ext (Bool.eq_false_iff.mpr (mt (fires _).mp v)) rfl

end
end Gacs.Paper.Gap15
