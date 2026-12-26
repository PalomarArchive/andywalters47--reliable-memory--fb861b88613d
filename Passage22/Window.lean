module

public import Passage22.Crossing

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk
open Ridge Ridge.Barrier Damage
open Stage.Doom
open Spine Spine.Passage.Chain
variable {g : Goal} {j : MachineStage g} {o x X y : ℤ} {a b t v u w h r p q z c l d s E : Time}
    {i k n m : ℕ} {e : j.New}

open Cradle.Glass.Onset (Charge block_zero outside injective)
variable {T : Time}

namespace Interval
variable (f : Interval j o d w E u a i)
include f

theorem charge (le : k ≤ 5000) (hit : ExitIn j o (Span.slot j.s u k)) :
    ∃ n s t, Charge j o u k n s t := by
  obtain ⟨y,s,t,date,event⟩ := hit
  obtain ⟨n,site,rfl⟩ := Cradle.Splice.spot event.here
  have wide := Debit.broadWidth j
  refine ⟨n,s,t,⟨by omega,date,site,event.called,event.here,event.gone,event.ending,event.doomed⟩,le,?_⟩
  intro inside
  have first : u ≤ s := le_self_add.trans (le_self_add.trans date.1)
  have last : s ≤ u+30000000000000000*j.s.high+3014000000000*j.s.high :=
    date.2.trans (add_le_add_left (Onset.limit j le) _)
  have bound : s ≤ a := by
    have room := f.room
    have pos := Damage.positive j.s
    rify at last room pos ⊢
    linarith only [last,room,pos]
  have hot := (f.warmAt _ ⟨first,bound⟩ _ inside).2
  change j.s.Q ≤ 8*min (posAge j (pitch j o n) s) (j.s.U-posAge j (pitch j o n) s) at hot
  have endAt : posAge j (pitch j o n) s = j.s.U-1 := event.ending.1
  omega

theorem distinct (one : Charge j o u k n s t) (two : Charge j o u m n r v)
    (lt : k < m) : False := by
  have last : r ≤ u+30000000000000000*j.s.high+3014000000000*j.s.high :=
    two.date.2.trans (add_le_add_left (Onset.limit j two.cap) _)
  have done : r+100000000000000*j.s.high ≤ E := by
    have room := f.room.trans f.done
    have pos := Damage.positive j.s
    rify at last room pos ⊢
    linarith only [last,room,pos]
  have past : u ≤ t := le_self_add.trans one.toRecord.early
  have warm := f.warm.trans (le_self_add.trans (f.early.trans past))
  have short := one.toRecord.close two.toRecord ((block_zero j one.cap).trans (block_zero j two.cap).symm)
  exact one.event.gone (Span.shortPrior f.init f.dry warm two.event
    (one.toRecord.separated two.toRecord lt) done short).2

theorem window :
    ∃ W, u ≤ W ∧ W ≤ u+30000000000000000*j.s.high ∧ ¬ExitIn j o W := by
  by_contra absent
  have select (k : Fin 5001) : ∃ n s t, Charge j o u k.val n s t := by
    have small : k.val ≤ 5000 := Nat.le_of_lt_succ k.isLt
    apply f.charge small
    by_contra no
    exact absent ⟨_,le_self_add.trans le_self_add,Onset.limit j small,no⟩
  choose n s t recd using select
  let tag : Fin 5001 → Fin 5000 := fun k =>
    ⟨Span.label j.s (n k),outside (recd k).event.site (recd k).edge⟩
  have inj : Function.Injective tag := by
    intro k m eq
    have same : Span.label j.s (n k) = Span.label j.s (n m) := congrArg Fin.val eq
    have key := injective (recd k).event.site (recd m).event.site (recd k).edge (recd m).edge same
    have one := recd k
    rw [key] at one
    rcases lt_trichotomy k.val m.val with lt|tie|gt
    · exact (f.distinct one (recd m) lt).elim
    · exact Fin.ext tie
    exact (f.distinct (recd m) one gt).elim
  have impossible := Fintype.card_le_of_injective tag inj
  rw [Fintype.card_fin,Fintype.card_fin] at impossible
  omega

end Interval
end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
