module

public import Mass22.Late

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Mass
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

variable {T : Time}
namespace Late
variable (f : Late j o c r T X z)
include f

/-- The same physical site must be a high marked home member at
every earlier date between the exact gap row and the loss read. -/
theorem origin (loss : Debit.Loss j o i u v) (time : 250*v < 250*r+halfRead j.s)
    (first : r ≤ l) (span : l ≤ u) :
    ∃ n, 2*n < j.s.Q ∧ Recall.Mark j o (pitch j o i) l n := by
  have wide := Span.wide j
  have pos := Damage.positive j.s
  have uv := loss.read.before
  have short : 8*u ≤ 8*l+halfRead j.s := by
    rify at pos wide first time uv ⊢;linarith only [pos,wide,first,time,uv]
  have room : u+100000000000000*j.s.high ≤ r+halfRead j.s := by
    rify at pos wide time uv ⊢;linarith only [pos,wide,time,uv]
  have safe := Break.pitch_guard f.cluster.dry (f.warm.trans first)
    (room.trans (Damage.half_end f.gap.toGapDates)) i loss.site
  have path : Recall.Path j o (pitch j o i) l u l :=
    ⟨Dawn.no_reverse j o l u,le_rfl,.inl safe⟩
  exact (Recall.from_loss loss).origin f.init path short le_self_add span
    (fun p date => safe p ⟨date.1,date.2.trans le_self_add⟩)

theorem record (index : k < count j.s) : ∃ i u v, Record j o r k i u v := by
  have charge := within j r index
  have size := Thrust.positive j
  have pos := Damage.positive j.s
  have room : slot j.s r k+terminalSpan j.s ≤ r+halfRead j.s := by
    unfold terminalSpan
    rify at charge size pos ⊢;linarith only [charge,size,pos]
  obtain ⟨y,u,v,date,event⟩ := f.exit (beginAt j r k) room
  obtain ⟨i,on,rfl⟩ := Cradle.Splice.spot event.here
  have loss : Debit.Loss j o i u v :=
    ⟨on,event.called,event.here,event.gone,event.ending,event.doomed⟩
  have early : v < slot j.s r k+3014000000001*j.s.high := by
    have last := date.2
    have soon := event.after
    unfold terminalSpan at last
    rify at last soon ⊢;linarith only [last,soon]
  have close : 250*v < 250*r+halfRead j.s :=
    (mul_lt_mul_of_pos_left early (by norm_num : (0:Time) < 250)).trans charge
  have ru := le_self_add.trans ((beginAt j r k).trans date.1)
  exact ⟨i,u,v,date,event,loss,f.origin loss close le_rfl ru,early,close,
    fun index => early.trans_le (first22 j r index)⟩

theorem different (one : Record j o r k i u v) (two : Record j o r n m a b)
    (lt : k < n) : i ≠ m := by
  intro eq
  subst m
  have rv := le_self_add.trans (one.start.trans one.event.before.le)
  obtain ⟨_,_,mark⟩ := f.origin two.loss two.close rv (one.separated two lt).le
  exact one.event.gone mark.home.2

theorem family : Family j o r := by
  have select (k : Fin (count j.s)) : ∃ i u v, Record j o r k.val i u v :=
    f.record k.isLt
  choose i u v data using select
  have order (k l : Fin (count j.s)) (lt : k < l) : v k < u l :=
    (data k).separated (data l) lt
  refine ⟨i,u,v,?_,?_,?_,order,data⟩
  · intro k l eq
    rcases lt_trichotomy k l with lt|same|gt
    · exact (f.different (data k) (data l) lt eq).elim
    · exact same
    exact (f.different (data l) (data k) gt eq.symm).elim
  · exact fun k l lt => (data k).event.before.trans (order k l lt)
  exact fun k l lt => (order k l lt).trans (data l).event.before

end Late

end
end Gacs.Paper.Frontier.Cradle.Glass.Mass
