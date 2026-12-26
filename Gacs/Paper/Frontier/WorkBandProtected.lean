module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandNoReplay
public import Gacs.Paper.Frontier.WorkBandNarrow
public import Gacs.Paper.Gap15.RimProtect
public import Gacs.Paper.Gap15.RimElapsed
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

/-! §20.2. On the direct guard a first possible rewrite would force a genuine prior capture on a prefix still carrying the original answer. Its changed tick contradicts the observed dwell. -/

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
variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val} (e : j.Task)
   (b : Stretch j e.x (seedAt j.s e.u) hi (j.s.Q/2)) {arg : Ten.Input j.U.S}
   (init : j.startBirth) (date : e.u ∈ Set.Icc (seedAt j.s e.u) hi)
   (data : Two j e.x (seedAt j.s e.u) hi arg) (clean : j.proper arg)
   (home : arg.center = fromRow j.r j.h e.x e.u)
   (paid : seedAt j.s e.u + (lead j.s:Time)*j.s.high ≤ hi)
   (clear : e.clearWork)
include b init date data clean home paid clear

theorem safeTerminal (alive : (j.U.Tr arg).1.kind ≠ .vac) :
    WindowCost.protectedPrefix j e.x hi e.v := by
  let a := Ribbon.receiver305 goal
  have room := Assembly.receiver.room goal
  have up : j.undoomed e.x hi := fun _ on =>
    (gate_home goal e b data clean home on).trans (decide_eq_false alive)
  have previous : decoded j.r j.h e.x e.u = arg.center := e.before.2.2.trans home.symm
  have on := e.event.2.1
  rw [previous] at on
  have toggle : (j.U.Tr arg).1.tick = !arg.center.2.1.tick :=
    (Caller.event _ _ _ _ arg on).2 alive
  have dry := rimSafe j e room init clear
  have safe := directGuard j e room init clear
  have lower := b.strip.elapsed b.room (seed_date (fundedStart j e room init clear)) paid
    (Loading.Post.firstCut a j e room init).2.1.now.2 b.late
  have early := (Twenty.first j.r j.h e.event).1
  have bound := e.event.2.2.2.trans (add_le_add_left early (2*j.s.next.high))
  refine WindowCost.protect b.strip (Doom.lateEnough paid) b.late dry safe b.room
    lower bound ?_ ?_
  · intro v d
    exact reserve_search b.room clear ((early.trans date.2).trans d.1)
      (d.2.trans e.event.2.2.2) le_rfl le_self_add le_rfl le_self_add
  intro c pos short cap
  have clip : Caller.Clip j e.x (seedAt j.s e.u) hi c (j.s.Q/2) :=
    ⟨room,b.strip,paid,b.late,up,pos.1.le,.inr short,
      fun y h q l r => dry y h q l (r.trans pos.2.le),
      fun i on w d => safe i on w ⟨d.1,d.2.trans pos.2.le⟩⟩
  have old : arg.center.2.1.kind ≠ .vac := by rw [home,←e.before.2.2];exact e.event.2.1
  have exactResult := (Finish.native a j b data clean old alive clip cap).2
  have steady := Fourteen.throughout (right_discrete (decoded_grid j.r j.h j.gridline))
    e.event.2.2.1 (date.2.trans pos.1.le) pos.2
  have live := e.event.2.1
  rw [← steady] at live
  have same := (exactResult.symm.trans (Nineteen.from_now j.gridline cap.1 live).symm).trans
    (steady.trans previous)
  have sameBit := congrArg (fun y : j.U.S => y.2.1.tick) same
  exact (Bool.not_eq_self _).mp (toggle.symm.trans sameBit)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
