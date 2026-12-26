module

public import Gacs.Paper.Frontier.Receiver
public import Gacs.Paper.Frontier.WorkBandWait
public import Gacs.Paper.Frontier.WorkBandCycleGoal
public import Gacs.Paper.Frontier.WorkBandScar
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

/-! §§16.4, 20.2. On a clear wide support, the only remaining way for an occupied wait to overrun is failure to supply the captured centre at a decision. No recovery service is assumed. -/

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

/-- A local statement through the decision only. It neither requires a
later switch nor inspects any particular neighbour value. -/
def KeepCenter (j : Stage D δ) :=
  ∀ o w t, Entry j o w → 3*j.s.high ≤ w → w ≤ t →
    Stretch j o (seedAt j.s w) t (j.s.Q/2) →
    seedAt j.s w+(lead j.s:Time)*j.s.high ≤ t →
    ∃ arg : Ten.Input j.U.S,
      arg.center.2.1 = (content j.r.tracks (block j.s j.L j.h o w)).2.1 ∧
      Two j o (seedAt j.s w) t arg

variable (goal : Goal) {j : Stage (Assembly.receiver.design goal) goal.val}
    (e : j.Pending)
open Loading

def uninterrupted :=
  ∀ t z, ¬hitAt j.s j.L j.h e.x e.a true z t

theorem wideDry (dry : uninterrupted goal e)
    (band : j.protectedBand e.y e.a u e.v) (stop : t ≤ e.v) :
    j.clearBand e.y u t := by
  intro z site s lo hi wet
  have active := (band z site s lo (hi.trans (add_le_add_left stop _))).1
  exact dry s z ⟨Twenty.sweep_inside (s:=j.s) e.watched.2.1 site,active,wet⟩

theorem noCase (dry : uninterrupted goal e) (keep : KeepCenter j) : ¬e.caseWork := by
  let a := Ribbon.receiver305 goal
  have room := Assembly.receiver.room goal
  have f := Stage.paid room j
  rintro ⟨rem,w,v,rec₀,early,guard,why⟩
  rcases why with ⟨_,u,z,s⟩|⟨time,_⟩
  · have band := wideDry goal e dry s.guard rec₀.order
    obtain ⟨t,_,go,miss⟩ := repeatedInput a j e f room s band rec₀.order
    have path : Stretch j e.y (seedAt j.s u) t (j.s.Q/2) :=
      ⟨(e.body f go.1.2).localize,room_of_width _ room,(Caller.early e s s.initial).opening,
        Caller.firstTime e s go,go.2.2⟩
    have entry : Entry j e.y u := ⟨s.repeated.old.1.1,s.repeated.oldOK,s.repeated.active⟩
    obtain ⟨y,old,pins⟩ := keep e.y u t entry s.initial go.1.1 path go.2.1
    exact miss ⟨y,old,pins⟩
  obtain ⟨t,_,go,miss⟩ := dry_wait a j e f room rec₀ early time
    (wideDry goal e dry guard le_rfl) rem.1
  have start := (rec₀.settled_before early _ ⟨le_rfl,le_self_add.trans (seed_date early).le⟩).2
  have path : Stretch j e.y (seedAt j.s w) t (j.s.Q/2) :=
    ⟨(e.body f go.1.2).localize,room_of_width _ room,start.opening,Ballot.lead_time go.2.1,go.2.2⟩
  have active : j.U.L.present (e.readAt w) := rec₀.same.symm ▸ e.watched.2.2.2.2
  exact miss (keep e.y w t ⟨rec₀.word.1.1,rec₀.valid,active⟩ early go.1.1 path go.2.1)

end Cycle

end
end Gacs.Paper.Frontier.WorkBand
