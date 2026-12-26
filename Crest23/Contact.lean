module

public import Crest23.Warm
public import Crest23.Mark
public import Crest23.ColdCentre

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Crest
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
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain



open Onset

/-- The central read of a real departure supplies a mark at the
earlier of that read and the cold margin. -/
theorem contact (dry : j.clearBand o d t) (warm : d+10*j.s.high ≤ a)
    (done : clockDate j.s a (ticks j.s+8) ≤ t)
    (on : i < j.s.Q) (small : 4*Phase.phase j (pitch j o i) a+8000000000048 ≤ j.s.Q)
    (exit : Phase.HoldTest.departure j o a (clockDate j.s a (ticks j.s+8))) :
    ∃ i u v, (i = j.s.Q/2 ∨ i = j.s.Q/2+400) ∧ Debit.Loss j o i u v ∧ a ≤ u ∧
      v ≤ clockDate j.s a (ticks j.s+8) ∧
      ∀ c < j.s.Q, (c = j.s.Q/2 ∨ c = j.s.Q/2+400) → ∀ n < 2*j.s.Q, Recall.Mark j o (pitch j o c) u n →
        Recall.Mark j o (pitch j o c) (min u (a+2820*j.s.high)) j.s.Q := by
  obtain ⟨v,_,vr,all,k,site,u,early,_,read,home,gone,ending,doomed⟩ := exit
  have eq := ending.near home.2 doomed
  change Control.midway j.s (stateRow j.r j.h o u k).addr.val at eq
  rw [Stage.Doom.raw home] at eq
  have base : k = j.s.Q/2 ∨ k = j.s.Q/2+400 := by
    unfold Control.midway Twelve.center at eq
    omega
  have loss : Debit.Loss j o k u v := ⟨site,read,home,gone,ending,doomed⟩
  have au := le_self_add.trans early.le
  have ur := read.before.le.trans vr
  have strip : j.Intact o a u := by
    refine ⟨?_,Break.pitch_guard dry warm (ur.trans done),?_⟩
    · intro y reach s lo hi
      exact dry y reach s ((le_self_add.trans warm).trans_lt lo)
        (hi.trans (add_le_add_left (ur.trans done) _))
    · intro s date
      exact all s ⟨date.1,date.2.trans_lt read.before⟩
  exact ⟨k,u,v,base,loss,au,vr,fun c on' near n size m =>
    Recall.cold_mark strip on small on' near m size au ur⟩

/-- One sweep and the patient suffix fit into nine hundred thousand half reads. -/
theorem sweep_price (endAt : a ≤ w+3000000000000*j.s.high) :
    clockDate j.s a (ticks j.s+8)+900000000001*j.s.high ≤ w+900000*halfRead j.s := by
  have wide := Span.wide j
  have pos := Damage.positive j.s
  have eq : clockDate j.s a (ticks j.s+8) = a+800000*halfRead j.s+8*j.s.high := by
    unfold clockDate ticks halfRead
    push_cast
    ring
  rw [eq]
  rify at pos wide endAt ⊢;linarith only [pos,wide,endAt]

theorem budget (j : MachineStage g) : 9000000*halfRead j.s ≤ j.s.next.high := by
  have fit := Spring.fullDuration j
  have next := Blank.duration j
  have nonneg := NNReal.coe_nonneg (halfRead j.s)
  rify at fit next ⊢;linarith only [fit,next,nonneg]
end
end Gacs.Paper.Frontier.Cradle.Glass.Crest
