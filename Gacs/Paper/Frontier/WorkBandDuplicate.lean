module

public import Gacs.Paper.Frontier.CallerTwiceOld
public import Gacs.Paper.Frontier.WorkBandRight

/-! §20.2 → §16.4. Every clean repeated capture has a real
retirement, a Wipe command at the entry to Process, or a failure
of the old inputs on more than one execution. This is a necessary
condition. It does not assume an intended new state or Finish. -/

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

variable {w z t : Time}
variable (e : j.Pending) (d : e.Successive w z t)
    (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v)
include d f room dry stop

theorem duplicate :
    ∃ b ≤ z, e.atDecision w b ∧
      ((∃ i < j.s.Q, (stateRow j.r j.h e.y b i).doomed = true) ∨
        wipe a j e.y (seedAt j.s w) b ∨
        ∀ arg : Ten.Input j.U.S, arg.center.2.1 = (e.readAt w).2.1 →
          ¬ Two j e.y (seedAt j.s w) b arg) := by
  obtain ⟨b,bz,go,problem⟩ := Caller.twice a j e d f room dry stop
  refine ⟨b,bz,go,?_⟩
  rcases problem with h|h|cases
  · exact .inl h
  · exact .inr (.inl h)
  refine .inr (.inr ?_)
  intro arg center agreed
  have span : Stretch j e.y (seedAt j.s w) b (j.s.Q/2) :=
    ⟨(e.body f go.1.2).localize,room_of_width _ room,(Caller.early e d d.initial).opening,Caller.firstTime e d go,go.2.2⟩
  let y := message a.frame j.n arg
  let program := machine (Live.Recover.Receiver.literal 305 128)
  obtain ⟨i,bad⟩ := cases y.old center (program.vote y.blur)
  exact exactVote a j span agreed i bad

end
end Gacs.Paper.Frontier.WorkBand
