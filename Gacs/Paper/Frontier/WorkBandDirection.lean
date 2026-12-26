module

public import Gacs.Paper.Frontier.Proper
public import Gacs.Paper.Frontier.WorkBandVoteRead

/-! §20.4. The direct and maintained decisions agree throughout the actual staggered period. Once Process has been crossed, follow each transfer to an earlier post-decision member. No arm or field is assumed to be fixed over time. -/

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
variable {arg : Ten.Input j.U.S} (b : Stretch j o lo hi pivot)

open Control


include b in
theorem afterProcess (data : Two j o lo hi arg) (clean : j.proper arg)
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
  · exact fun _ => ready a j b data clean on inside h
  · intro neq
    have ne : Ballot.ageAt j x u ≠ j.s.process := neq
    exact old k on (lt_of_le_of_ne h (Ne.symm ne))
  · exact mature j on (b.strip.rows _ inside) ((b.run on).tests _ inside) h old

include b in
theorem common (data : Two j o lo hi arg) (clean : j.proper arg) (on : i < j.s.Q) :
    let z := (j.U.Tr arg).1
    let row := stateRow j.r j.h o hi i
    row.doomed = decide (arg.center.2.1.kind = .vac ∨ z.kind = .vac) ∧
      row.growing = fun k => !row.doomed && z.approval k := by
  intro z row

  have m := afterProcess a j b data clean ⟨le_self_add.trans b.time,le_rfl⟩ i on
    (Ballot.above b.strip on b.room b.late b.time)
  have eq := vote_issued a j arg
  rw [Finish.issuedExact a j clean] at eq
  refine ⟨m.1.trans eq,?_⟩
  have first : row.doomed = !Control.retainVote z := m.1
  rw [first]
  exact m.2.1

end Decision

end
end Gacs.Paper.Frontier.WorkBand
