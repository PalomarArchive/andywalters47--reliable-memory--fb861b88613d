module

public import Gacs.Paper.Frontier.ShelterFeedGoal

/-! §§19 and 20. After a strike one intact evaluation still
contains the complete staggered decoder and the hold interval
between its last action and the interpreter reset. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}



open Caller.Field Live.Parity.Height Live.Recover



namespace Record
variable (p : Record e r)

theorem deck : Serving.Deck j e.x p.a p.b p.i (WorkBand.threshold j.s r) :=
  ⟨p.run.passage.strip,p.run.passage.room,p.run.passage.time,fun {_} => p.beforeInit _,
    fun {_ _} on lo hi h => p.run.passage.thawed p.beforeInit on lo hi (h.trans le_self_add)⟩

theorem complete : Serving.Bounded j e.x p.a p.b p.dates
    (WorkBand.threshold j.s r) (resetAge j.s r) := by
  constructor
  intro i on n low high
  have small := (p.beforeInit i on).trans_le low
  have site : p.i < j.s.Q := Nat.lt_of_succ_lt p.core.inner.2
  have dist : heightAt j e.x p.i p.b ≤ heightAt j e.x i p.b + j.s.Q :=
    pitch_distance (s:=j.s) (n:=j.s.Q)
      (p.run.passage.strip.rows p.b ⟨p.within.2.1.le,le_rfl⟩).2.1 on p.i site (by omega) (by omega)
  rw [p.late] at dist
  have late : n < heightAt j e.x i p.b := by
    unfold endRound at dist
    unfold resetAge Eval.unit at high
    have := (stages j.s).1
    omega
  have spot := p.cutAt on small late
  exact ⟨spot.date,spot.atAge,spot.rose⟩

theorem corrected (y : Fin 3) (i : Fin (wordLength j.s))
    (range : t ∈ Set.Icc p.a p.b)
    (early : sendAge j.s r ≤ heightAt j e.x i.val t)
    (before : heightAt j e.x i.val t < resetAge j.s r) :
    (Post.memory j e.x i.val t).narrow (argumentAddr y).val =
      Ribbon.normalized ((Ribbon.receiver305 g).headerWidth j.n) (sourceRail y)
        (Serving.snap j e.x p.dates (jobBegin j.s r y)) i := by
  apply sendCorrected (Ribbon.receiver305 g) j p.deck p.complete r y i _ le_rfl range early before
  exact le_self_add.trans (le_self_add.trans le_self_add)

end Record

#print axioms Record.corrected
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
