module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.CallerMust
public import Gacs.Paper.Frontier.WorkBandReentry
public import Gacs.Paper.Frontier.WorkBandAllJobs
public import Gacs.Paper.Frontier.WorkBandChoice
public import Gacs.Paper.Frontier.CallerDuplicate
public import Gacs.Paper.Frontier.CallerConsecutive

/-! `obstruction` and `must` of CallerMust, statements unchanged. Under the present writer a repeated word on a clear band is refuted outright: the machine's own input has two fed passes, so the captured block holds the new state, which differs from the old one. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage Stage.Pending
set_option maxRecDepth 3600

variable (e : j.Pending) (d : e.Successive w z t)
    (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v)

include d f room dry stop

/-- On a clear band the repeated word cannot occur past the decision with every column kept:
the passes of the machine's own input are fed, so the block captured at `t` holds the new
state, and a step always changes the state. -/
theorem noRepeat (bz : b ≤ z) (go : e.atDecision w b) (alive : j.undoomed e.y b) : False := by
  have span : WorkBand.Stretch j e.y (seedAt j.s w) b (j.s.Q/2) :=
    ⟨(e.body f go.1.2).localize,room_of_width _ room,(early e d d.initial).opening,
      firstTime e d go,go.2.2⟩
  let arg := WorkBand.Cycle.atMachine a j e.y (seedAt j.s w) b
  have data : WorkBand.Two j e.y (seedAt j.s w) b arg := WorkBand.Cycle.actualFeeds a j span
  have clean : j.proper arg := WorkBand.Cycle.machineClean a j
  have start : seedAt j.s w ≤ w := le_self_add.trans (seed_date d.initial).le
  have center : arg.center = e.readAt w :=
    WorkBand.Cycle.machineHome a j span ⟨start,go.1.1⟩ d.repeated.old.1.1 d.repeated.active
  have old : arg.center.2.1.kind ≠ .vac := by rw [center];exact d.repeated.active
  have kept : (WorkBand.issued a j arg).kind ≠ .vac := by
    intro bad
    have on : 0 < j.s.Q := by have := (stages j.s).1; omega
    exact Bool.false_ne_true ((alive 0 on).symm.trans
      ((WorkBand.retire a j span data on).trans (decide_eq_true (.inr bad))))
  have live : (j.U.Tr arg).1.kind ≠ .vac := by
    rw [← WorkBand.Finish.issuedExact a j clean];exact kept
  have cs := clipped e d f room dry stop bz go alive
  have out := (WorkBand.Finish.native a j span data clean old live cs d.repeated.fresh).2
  have read := (Nineteen.retained_at j.gridline d.repeated.fresh.self).symm.trans out
  have eq : (e.readAt w).2.1 = (j.U.Tr arg).1 :=
    congrArg (fun y : j.U.S => y.2.1) (d.repeated.same.trans read)
  have mark := event (a.frame.lev j.n) (a.frame.slots j.n) a.frame.program.rules
    (a.frame.args j.n) arg old
  rw [center] at mark
  have flip : (j.U.Tr arg).1.tick = !(e.readAt w).2.1.tick := mark.2 live
  rw [eq] at flip
  exact (Bool.not_eq_self _).mp flip.symm

theorem obstruction (bz : b ≤ z) (go : e.atDecision w b) (alive : j.undoomed e.y b)
    (awake : ¬Field.wipe a j e.y (seedAt j.s w) b) : contradictionAt a j e w b := by
  have _ := awake
  exact (noRepeat a j e d f room dry stop bz go alive).elim

theorem must :
    ∃ b ≤ z, e.atDecision w b ∧
      ((∃ i < j.s.Q, (stateRow j.r j.h e.y b i).doomed = true) ∨
        Field.wipe a j e.y (seedAt j.s w) b ∨ contradictionAt a j e w b) := by
  obtain ⟨b,bz,go⟩ := reaches e d f room dry
  refine ⟨b,bz,go,?_⟩
  by_cases dead : ∃ i < j.s.Q, (stateRow j.r j.h e.y b i).doomed = true
  · exact .inl dead
  have alive : j.undoomed e.y b := fun i k =>
    Bool.eq_false_iff.mpr (fun h => dead ⟨i,k,h⟩)
  exact .inr (or_iff_not_imp_left.mpr (obstruction a j e d f room dry stop bz go alive))

end
end Gacs.Paper.Frontier.Caller

