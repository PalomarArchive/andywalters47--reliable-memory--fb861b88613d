module

public import Gacs.Paper.S17.GateFull
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. The new payment rule is read from the same controller as
the remaining clock. Both the signal and its rear are charged on
actual, possibly asynchronous observed neighborhoods. -/

@[expose] public section

namespace Gacs.Paper.Control
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open Eleven Twelve Thirteen Fourteen
variable {s : Level}

/-- The program cannot alter this timer through its result register. -/
theorem put_syncWait (z : D s) (x : Decision) :
    (put z x).syncWait = z.syncWait := by
  unfold put
  split <;> rfl

/-- Even on a new member, both the timer and the formal eligibility
rule give zero for an inactive source. -/
theorem meter_write {i : Ten.Input (S s)} {z : D s}
    (a : Follows i z) (live : z.kind = .member) :
    meter z = syncClock i := by
  have h : (change i).kind = .member := a.kind.symm.trans live
  obtain ⟨x,e⟩ := a.on (by rw [live]; decide)
  change (if z.kind = .member then z.syncWait else (0 : Counter 128)) = syncClock i
  rw [ite_eq_left live,e,put_syncWait]
  change (if i.center.2.kind = .member ∧ (change i).kind = .member then syncClock i
    else if i.center.2.kind ≠ .vac ∧ ((change i).kind = .germ ∨ (change i).kind = .latent) then hueMarks i else 0 : Counter 128) = _
  by_cases w : i.center.2.kind = .member
  · exact ite_eq_left ⟨w,h⟩
  have bad : ¬Gate.eligible i (slots i) := fun y => w y.1
  refine (ite_eq_right fun k => w k.1).trans
    ((ite_eq_right (show ¬(i.center.2.kind ≠ .vac ∧ ((change i).kind = .germ ∨ (change i).kind = .latent)) from
      fun k => absurd k.2 (by rw [h];decide))).trans ?_)
  unfold syncClock Gate.clock Gate.charge
  rw [decide_eq_false bad]
  rfl
end Gacs.Paper.Control

namespace Gacs.Paper.Frontier.Stage.Chain
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section
open Fifteen Gap15 Control.Gate
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {k n l : ℕ} {a b t u : Time}

variable {r : Bool}

/-- An observed unit edge gives a genuine lattice pitch on any
physical read, with no assumption on either endpoint letter. -/
theorem siteAt (adj : (j.readControl x u).adjacent r = true) :
    (j.readControl x u).side r = j.cell (j.A.h (Gap15.near j.A x r) u) := by
  apply congrArg j.cell
  let i := Ten.neighborhood j.M.L j.M.B (atTime j.A.h u) x
  change (ports j.M.L i).side r = j.A.h (Gap15.near j.A x r) u
  change (ports j.M.L i).adjacent r = true at adj
  simp only [ports] at adj ⊢
  split at adj
  · rename_i h
    rw [ite_eq_left h.2]
    exact Gap15.contactSite (A:=j.A) (x:=x) (t:=u) (j:=r) adj
  contradiction


def storedMeter (j : Stage p d) (z : j.L.S) := Control.meter (j.cell z).2

/-- When both ports are visible, the read and physical pitch timers coincide. -/
theorem slot_eq (adj : ∀ w, (j.readControl x u).adjacent w = true) :
    Control.slots (j.readControl x u) = slot j (storedMeter j) x u := by
  unfold Control.slots slot
  congr 1
  funext w
  rw [siteAt (adj w)]
  rfl

/-- The controller pays exactly the required price in every dense read. -/
theorem meter_dense (j : Stage p d) : followsMeter j (storedMeter j) := by
  intro x u z write _ live adj
  have call := j.physical (atTime j.h u) x z write
  refine (Control.meter_write call live).trans ?_
  change Control.syncClock (j.readControl x u) = _
  rw [Control.syncClock,slot_eq adj]

/-- In a surviving disagreement the gate authorizes every required
minimum-height move, including at the farthest used site. -/
theorem Duel.actuator (q : Duel j x k a b) (r : Bool) (l : n < 20)
    (after : a+2772*j.s.high ≤ t) (paid : t+266*j.s.high ≤ b) :
    Control.permitted (eye j x k r n t) := by
  have range : t ∈ Set.Icc a b := ⟨le_self_add.trans after,le_self_add.trans paid⟩
  have adj : ∀ w, (eye j x k r n t).adjacent w = true :=
    fun w => (q.view_sides r (by omega : n ≤ 42) range w).1
  unfold Control.permitted eye
  rw [slot_eq (j:=j) (x:=pointAt j x k r n) (u:=t) adj]
  exact q.actuator_ready r l (meter_dense j) after paid

end
end Gacs.Paper.Frontier.Stage.Chain
