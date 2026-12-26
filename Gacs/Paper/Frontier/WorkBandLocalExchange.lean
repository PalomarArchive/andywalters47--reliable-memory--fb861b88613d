module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandProtected
public import Gacs.Paper.Frontier.WorkBandExchange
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

/-! §20.2. Both outputs of the real staggered computation on just the direct guard. No external clock or arm progress is an input. -/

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

theorem localExchange (last : hi ≤ e.v) :
    ∃ out, Wired goal e out arg := by
  have room := Assembly.receiver.room goal
  have dry := rimSafe j e room init clear
  have safe := directGuard j e room init clear
  by_cases gone : (j.U.Tr arg).1.kind = .vac
  · obtain ⟨out,equal,blank,proof⟩ := vacated goal e b init date data clean gone last paid dry
    exact ⟨out,equal,proof,.inl blank⟩
  have up : j.undoomed e.x hi := fun _ on =>
    (gate_home goal e b data clean home on).trans (decide_eq_false gone)
  have stop := safeTerminal goal e b init date data clean home paid clear gone
  have clip : Caller.Clip j e.x (seedAt j.s e.u) hi e.v (j.s.Q/2) :=
    ⟨room,b.strip,paid,b.late,up,last,.inr stop,dry,safe⟩
  have cap := terminal j e room init clear (clip.alive e.v ⟨last,le_rfl⟩).1
  obtain ⟨out,same,_,proof,encoded⟩ :=
    five goal e b init date data clean gone ⟨paid,last,.inr stop,dry,safe,cap⟩ home
  exact ⟨out,same,proof,.inr encoded⟩

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
