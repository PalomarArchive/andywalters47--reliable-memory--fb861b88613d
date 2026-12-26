module

public import Gacs.Paper.Frontier.WorkBandChoice
public import Gacs.Paper.Frontier.WorkBandDuplicate

/-! §16.4. The remaining clean split and repeat obstructions
are brought to the same two-pass input test. If retirement is
appropriate, the whole strip is retiring. A single retirement
by itself no longer obstructs the proof. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Fourteen Fifteen
open Stage Stage.Ballot
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Caller.Field
open Live.Caller.Ballots
open Stage.Pending
variable (e : j.Pending) {w v₀ z t : Time}

def readyAt (w b : Time) :=
  ∃ arg : Ten.Input j.U.S, arg.center.2.1 = (e.readAt w).2.1 ∧
    Two j e.y (seedAt j.s w) b arg

variable (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
include f room

theorem dissent (d : e.Record e.v w v₀) (cost : 3*j.s.high ≤ w) (dis : e.dissentAt w t e.v) :
    ¬ readyAt a j e w t := by
  rintro ⟨arg,_,data⟩
  have start := (d.settled_before cost _ ⟨le_rfl,le_self_add.trans (seed_date cost).le⟩).2
  have pass : Stretch j e.y (seedAt j.s w) t (j.s.Q/2) :=
    ⟨(e.body f dis.2.1.1.2).localize,room_of_width _ room,start.opening,Ballot.lead_time dis.2.1.2.1,dis.2.1.2.2⟩
  exact together a j pass data dis.2.2

theorem dry_wait (d : e.Record e.v w v₀) (cost : 3*j.s.high ≤ w)
    (early : e.roomAt w) (dry : j.clearBand e.y (leadIn j.s w) e.v)
    (debt : e.unresolved) :
    ∃ t ≤ e.v, e.atDecision w t ∧ ¬ readyAt a j e w t := by
  obtain ⟨t,dis⟩ := d.dry_dissent f room debt cost early dry
  exact ⟨t,dis.1,dis.2.1,dissent a j e f room d cost dis⟩

theorem repeat_case (d : e.Successive w z t)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v) :
    ∃ b ≤ z, e.atDecision w b ∧
      ((∀ i < j.s.Q, (stateRow j.r j.h e.y b i).doomed = true) ∨
        wipe a j e.y (seedAt j.s w) b ∨ ¬ readyAt a j e w b) := by
  obtain ⟨b,bz,go,cases⟩ := duplicate a j e d f room dry stop
  refine ⟨b,bz,go,?_⟩
  by_cases q : readyAt a j e w b
  · obtain ⟨arg,same,data⟩ := q
    rcases cases with ⟨i,on,r⟩|h|bad
    · have pass : Stretch j e.y (seedAt j.s w) b (j.s.Q/2) :=
        ⟨(e.body f go.1.2).localize,room_of_width _ room,(Caller.early e d d.initial).opening,
          Caller.firstTime e d go,go.2.2⟩
      exact .inl fun k h =>
        (retire a j pass data h).trans ((retire a j pass data on).symm.trans r)
    · exact .inr (.inl h)
    exact (bad arg same data).elim
  exact .inr (.inr q)

end
end Gacs.Paper.Frontier.WorkBand
