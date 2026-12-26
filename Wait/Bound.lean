module

public import Wait.Tags
public import Wait.Quit

/-! CLAUDE_1, 23 December 2026. §§19, 20.2. `waitTrace` as the bound it is used for. One input is left, and
only for a strike on the middle pass: the voted side flags of passes 0 and 2 agree (`TagsStay`). Two
statements that supply it: equal stored copies at the first pass, or a flag carried in the side word. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
open WorkBand.Cycle.Deposit.Charge
variable {g : Goal} {j : MachineStage g} {t u v w z : Time} {q : j.RecoveryWindow}

/-- No repeated read, once the flags of passes 0 and 2 agree. -/
theorem no_repeat_tags (init : j.startBirth) {e : j.Pending} (h : Reread e u z w v q)
    (stop : w ≤ e.v) (tags : ∀ s : Six.Schedule q, Duet.Any.TagsStay q s) : False := by
  obtain ⟨s,homes⟩ := Duet.Any.reads_every init h
  obtain ⟨m,k,z₀,fit,pass⟩ := Duet.Any.one_input s (tags s)
  have center : z₀.vote.arg.center = e.readAt u := homes k z₀ fit
  have occupied : z₀.vote.arg.center.2.1.kind ≠ .vac := by
    rw [center]; exact h.pair.repeated.active
  by_cases out : (Shelter.Any.issuedBy (g:=g) z₀.vote.arg).kind = .vac
  · exact no_quit init h stop s m z₀.vote.arg z₀.vote.clean center out pass
  have both : Any.Twin s z₀.vote.arg m := Any.twin s (fun r ne => by
    obtain ⟨p,ok,eq⟩ := pass r ne
    refine ⟨p.vote,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2,⟨?_,?_⟩,congrArg j.U.Tr eq⟩
    · rw [eq]; exact occupied
    rw [eq]; exact out)
  obtain ⟨b,held⟩ := voted_wide init h.pair stop h.place h.date h.first h.last s both
  let a := Ribbon.receiver305 g
  have mark := Caller.event (a.frame.lev j.n) (a.frame.slots j.n) a.frame.program.rules
    (a.frame.args j.n) z₀.vote.arg occupied
  rw [center] at mark
  exact Caller.wide_failed a j e h.pair.repeated (z:=Any.output z₀.vote.arg b) mark held

/-- **The wait bound.** `TagsStay` speaks only of schedules whose middle pass is struck. -/
theorem wait_bound (init : j.startBirth) (e : j.Pending) (h : WorkBand.account g j e)
    (tags : ∀ u z w v q, Reread e u z w v q → ∀ s : Six.Schedule q, Duet.Any.TagsStay q s) :
    e.v+6*j.s.high < e.u+j.s.next.high := by
  rcases wait_read init e h with paid|again
  · exact paid
  obtain ⟨u,z,w,v,q,r⟩ := read_word again
  exact (no_repeat_tags init r (r.record.word.1.2.1.trans r.record.last.1) (tags u z w v q r)).elim

theorem wait_bound_equal (init : j.startBirth) (e : j.Pending) (h : WorkBand.account g j e)
    (tags : ∀ u z w v q, Reread e u z w v q → ∀ s : Six.Schedule q, Duet.Any.EqualTags q s) :
    e.v+6*j.s.high < e.u+j.s.next.high :=
  wait_bound init e h fun u z w v q r s => (tags u z w v q r s).stay

theorem wait_bound_word (init : j.startBirth) (e : j.Pending) (h : WorkBand.account g j e)
    (tags : ∀ u z w v q, Reread e u z w v q → ∀ s : Six.Schedule q, Duet.Any.FlagInWord q s) :
    e.v+6*j.s.high < e.u+j.s.next.high :=
  wait_bound init e h fun u z w v q r s => (tags u z w v q r s).stay

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.wait_bound
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.wait_bound_word
