module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandInputCut
public import Gacs.Paper.Frontier.WorkBandProgress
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
public import Finish.Opening

/-! §20.2. Reduce the pinned damage-free goal to startup, delivery to the processors, and a simultaneous visible read. This implication does not assume any wait path, Finish, advance deadline or later switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}


namespace Cycle
open Stage.Pending
variable (goal : Goal) (j : Stage (Assembly.receiver.design goal) goal.val)

/-- The actual argument taps on at least two passes.
Only the centre is specified. No clean-neighbour assumption. -/
def loaded (o : ℤ) (w t : Time) (x : Ten.Input j.U.S) :=
  Two j o (seedAt j.s w) t x ∧ j.proper x ∧
  x.center = content j.r.tracks (block j.s j.L j.h o w)

/-- At a genuine capture obtain one commonOn input exclusively from the
observed history through the first decision. -/
def Delivery :=
  ∀ o w t, Entry j o w → 3*j.s.high ≤ w → w ≤ t →
    Stretch j o (seedAt j.s w) t (j.s.Q/2) →
    seedAt j.s w+(lead j.s:Time)*j.s.high ≤ t →
    ∃ x, loaded goal j o w t x

/-- Wide observations must justify *one* time for both sides. We do
not assume this for the direct strip alone. -/
def SeenTogether :=
  ∀ e : j.Task, e.clearWork → Twenty.guarded j.r j.h e.x e.a true →
    ∀ hi, Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2) →
    e.u ≤ hi → seedAt j.s e.u+(lead j.s:Time)*j.s.high ≤ hi → hi ≤ e.v →
    ∃ x y, loaded goal j e.x e.u hi x ∧ Ten.clean j.U.L y ∧
      j.sees x = j.sees y ∧ neighborhoodAt goal e y

theorem Delivery.keeps (h : Delivery goal j) : KeepCenter j := by
  intro o w t entry cost up b paid
  obtain ⟨x,pins,_,home⟩ := h o w t entry cost up b paid
  exact ⟨x,congrArg (fun v : j.U.S => v.2.1) home,pins⟩

theorem feedCut (init : j.startBirth) (localIn : Delivery goal j)
    (joint : SeenTogether goal j) (e : j.Task) (clear : e.clearWork) : InputCut goal e := by
  have room := Assembly.receiver.room goal
  have safe : protectedReads j.r j.h :=
    fun _ _ => Nineteen.transparent j.r j.h j.gridline j.ground.regular
      (j.guarded_handover room init)
  have entry := entering j e safe
  have home := (Nineteen.retained_at j.gridline entry.1.self).symm
  intro hi b date paid last
  by_cases wide : Twenty.guarded j.r j.h e.x e.a true
  · obtain ⟨x,y,⟨pins,clean,center⟩,valid,same,read⟩ :=
      joint e clear wide hi b date.2 paid last
    exact ⟨x,y,pins,clean,valid,same,
      (j.center_sees same.symm).trans (center.trans home),read⟩
  obtain ⟨x,pins,clean,center⟩ :=
    localIn e.x e.u hi entry (fundedStart j e room init clear) date.2 b paid
  exact ⟨x,x,pins,clean,clean.1,rfl,center.trans home,fun h => (wide h).elim⟩

/-- Sufficient for the entire clean branch, including the non-stall clause.
Each of the three hypotheses is still owed on the same installation. -/
theorem cleanJoin
    (init : ∀ g (j : Stage (Assembly.receiver.design g) g.val), j.startBirth)
    (localIn : ∀ g (j : Stage (Assembly.receiver.design g) g.val), Delivery g j)
    (joint : ∀ g (j : Stage (Assembly.receiver.design g) g.val), SeenTogether g j) :
    Target Assembly.receiver := by
  intro g j
  exact ⟨progress g j (init g j) (Delivery.keeps g j (localIn g j)),
    fun e clear => atFirst g e (init g j) clear
      (feedCut g j (init g j) (localIn g j) (joint g j) e clear)⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
