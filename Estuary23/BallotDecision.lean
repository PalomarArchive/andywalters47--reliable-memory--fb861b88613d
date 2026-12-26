module

public import Gacs.Paper.Frontier.Proper
public import Estuary23.BallotLinks
public import Estuary23.BallotJobs

/-! The decision argument through the Process boundary, without a later high-clock premise. -/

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


namespace Decision
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots
variable {arg : Ten.Input j.U.S} (b : BallotSpan j o lo hi pivot)

include b
theorem correctAtVote (data : Two j o lo hi arg) (clean : j.proper arg)
    (on : i < j.s.Q) (time : t ∈ Set.Icc lo hi)
    (old : heightAt j o i t + 1 = j.s.process) :
    Live.decision (Caller.bank a.frame j.n (j.h (point j o i) t)).votes =
      Eval.marked (j.U.Tr arg).1 := by
  rw [← Finish.issuedExact a j clean]
  obtain ⟨bad,ok⟩ := data.valid
  apply marks _ _ bad
  intro r h
  funext l
  obtain ⟨width,inside⟩ := fitsLane a j (issued a j arg) l
  have k := Ballots.spanSize j.s r b.room
  exact Ballots.broadcastAtVote b (sized a) on inside (ok r h) width time (by unfold Ballots.hops;omega)

end Decision

end
end Gacs.Paper.Frontier.WorkBand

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


namespace Decision
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots
variable {arg : Ten.Input j.U.S} (b : BallotSpan j o lo hi pivot)

include b
theorem readyAtVote (data : Two j o lo hi arg) (clean : j.proper arg)
    (on : i < j.s.Q) (time : t ∈ Set.Icc lo hi)
    (phase : j.s.process ≤ heightAt j o i t) :
    (j.cell (j.h (point j o i) t)).2.result = Eval.marked (j.U.Tr arg).1 := by
  let y := point j o i
  have orig := b.run on
  have run : MemberRun j.A y lo t := ⟨j.ground,time.1,fun _ h =>
    orig.live _ ⟨h.1,h.2.trans time.2⟩,fun _ h => orig.tests _ ⟨h.1,h.2.trans time.2⟩⟩
  have small := openingBelow b.strip on b.room b.start b.time
  have upper : j.s.process < ageAt j y t + 1 := Nat.lt_succ_of_le phase
  obtain ⟨u,v,after,before,call,last,_,result,_⟩ := sourceAt run
    (fun _ h => Ballot.notCut b.strip on b.time _ ⟨h.1,h.2.trans time.2⟩)
    j.s.process 1 (fun q => (j.cell q).2.result)
    (fun s => Live.decision (Caller.bank a.frame j.n (j.h y s)).votes)
    (by
      intro g k h diff
      obtain ⟨u,act,eq⟩ := PairGrid.active (A:=j.A) g run h diff
      refine ⟨u,act,eq,fun _ => ?_⟩
      have live : (j.cell (j.h y (g.date (k+1)))).2.kind = .member :=
        run.live _ ⟨(g.point h).1,(g.point h).2.1⟩
      exact Caller.recorded a j (x:=j.h y u) ⟨_,rfl,act.called⟩ (live.trans_ne (by decide)))
    small upper
  exact result.symm.trans (correctAtVote a j b data clean on
    ⟨after.le,call.before.le.trans (before.trans time.2)⟩ last)

end Decision

end
end Gacs.Paper.Frontier.WorkBand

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


namespace Decision
open Caller.Field
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)


open Live.Caller.Ballots
variable {arg : Ten.Input j.U.S} (b : BallotSpan j o lo hi pivot)

open Control


include b in
theorem afterProcessAtVote (data : Two j o lo hi arg) (clean : j.proper arg)
    (time : t ∈ Set.Icc lo hi) :
    committed j o (Eval.marked (j.U.Tr arg).1) (atTime j.h t) := by
  refine row_induction (g:=j.h) j.gridline _ ?_ time
  intro w here earlier k on high
  let x := point j o k
  change j.s.process < Ballot.ageAt j x w at high
  change markedAs _ (j.cell (j.h x w)).2
  have run : MemberRun j.A x lo w := (b.run on).during le_rfl here.1 here.2
  have early := openingBelow b.strip on b.room b.start b.time
  have safe := Ballot.notCut b.strip on b.time
  rcases lastVoteRead j run (fun _ h => safe _ ⟨h.1,h.2.trans here.2⟩) early high with
    ⟨u,interval,same⟩|⟨u,interval,call,h⟩
  · rw [←same]
    unfold Ballot.ageAt at high
    rw [←same] at high
    exact earlier u interval k on high
  have inside : u ∈ Set.Icc lo hi := ⟨interval.1,interval.2.le.trans here.2⟩
  have old := earlier u interval
  have live := run.live u ⟨interval.1,interval.2.le⟩
  have endLive := run.live w ⟨here.1,le_rfl⟩
  apply maintainDecision (input:=j.inputAt x u)
    (j.physical (atTime j.h u) x _ call.called) live endLive (Ballot.notLast b.strip on u ⟨interval.1,interval.2.trans_le here.2⟩)
  · change Ballot.ageAt j x u ≠ 0
    have q := (stages j.s).1
    have room := (Seventeen.decision_room j.s).1
    omega
  · exact fun _ => readyAtVote a j b data clean on inside h
  · intro neq
    have ne : Ballot.ageAt j x u ≠ j.s.process := neq
    exact old k on (lt_of_le_of_ne h (Ne.symm ne))
  · exact mature j on (b.strip.rows _ inside) ((b.run on).tests _ inside) h old

end Decision

end
end Gacs.Paper.Frontier.WorkBand
