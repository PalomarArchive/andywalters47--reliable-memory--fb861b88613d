module

public import Passage22.Charges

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

theorem Strip.subdry (f : Strip j o d w t) (wa : w ≤ a) (bt : b ≤ t) : j.clearBand o a b :=
  fun z inside r lo hi => f.dry z inside r
    ((le_self_add.trans (f.warm.trans wa)).trans_lt lo) (hi.trans (add_le_add_left bt _))

theorem Strip.intact (f : Strip j o d w t) (wa : w ≤ a) (bt : b ≤ t)
    (first : ∀ v ∈ Set.Icc a (a+3*j.s.high), Nineteen.cohort j.r j.h o v)
    (ban : ¬Phase.HoldTest.departure j o a b) : j.Intact o a b := by
  have safe := Break.pitch_guard f.dry (f.warm.trans wa) bt
  exact ⟨f.subdry wa bt,safe,Phase.HoldTest.hold safe first ban⟩

/-- In the absence of a recent loss the last part of the interval is
an actual intact cohort. No alignment with a switching row is assumed. -/
theorem Strip.settledRow (f : Strip j o d w t)
    (wa : w ≤ a) (date : a+4000000000000*j.s.high = v) (done : v ≤ t)
    (none : ∀ i r p, a ≤ r → r ≤ v → Debit.Loss j o i r p → False) :
    ∃ z, j.Intact o z v ∧ EarlyStrip.margin j z < v := by
  have pos := Damage.positive j.s
  have room : a+3014000000000*j.s.high ≤ v := by
    rify at date pos ⊢
    linarith only [date,pos]
  have no : ¬ExitIn j o a := by
    rintro ⟨y,r,p,range,event⟩
    obtain ⟨i,site,rfl⟩ := Cradle.Splice.spot event.here
    exact none i r p range.1 (range.2.trans room)
      ⟨site,event.called,event.here,event.gone,event.ending,event.doomed⟩
  have band : PaidBand (g:=g) j o a t :=
    ⟨(Damage.checked_from f.dry).later (f.warm.trans wa),f.row,Span.floor (f.warm.trans wa),
      fun _ h => f.spent _ ⟨wa.trans h.1,h.2⟩,room.trans done,
      fun _ h _ mem => paid_if_no_exit no h mem⟩
  obtain ⟨z,lo,hi,first⟩ := band.cohort
  have az : a ≤ z := le_self_add.trans lo
  refine ⟨z,f.intact (wa.trans az) done first ?_,?_⟩
  · rintro ⟨p,_,stop,_,i,on,r,early,_,read,here,gone,edge,doom⟩
    exact none i r p (az.trans (le_self_add.trans early.le)) (read.before.le.trans stop)
      ⟨on,read,here,gone,edge,doom⟩
  change z+2820*j.s.high < v
  rify at hi date pos ⊢
  linarith only [hi,date,pos]

def pay (j : MachineStage g) (o : ℤ) (s v : Time) :=
  s+1000000000000000*halfRead j.s+rent j o s v

theorem pay_mono (j : MachineStage g) (o : ℤ) (s : Time) : Monotone (pay j o s) :=
  fun _ _ h => add_le_add_right (rent_mono j o s h) _

theorem Coast.interrupt (f : Coast j o d w t s)
    (start : s+100000*halfRead j.s ≤ v) (stop : v ≤ s+2*length j.s)
    (lag : u+j.s.low/4 ≤ v) (near : v ≤ u+j.s.high) :
    pay j o s u+1000*j.s.high ≤ pay j o s v ∨
      ∃ z, j.Intact o z v ∧ EarlyStrip.margin j z < v := by
  have size := Span.wide j
  have pos := Damage.positive j.s
  have room : s+4000000000000*j.s.high ≤ v := by
    rify at size pos start ⊢
    linarith only [size,pos,start]
  obtain ⟨a,eq⟩ := exists_add_of_le (le_add_self.trans room)
  rw [add_comm] at eq
  have sa : s ≤ a := le_of_add_le_add_right (room.trans eq.le)
  by_cases hit : ∃ i r p, a ≤ r ∧ r ≤ v ∧ Debit.Loss j o i r p
  · obtain ⟨i,r,p,lo,hi,loss⟩ := hit
    left
    unfold pay
    rw [add_assoc (s+_)]
    exact add_le_add_right (f.jump lag near ⟨sa.trans lo,hi.trans stop⟩ hi
      (eq.le.trans (add_le_add_left lo _)) loss) _
  right
  exact f.toStrip.settledRow (le_self_add.trans (f.first.trans sa)) eq.symm
    (stop.trans (le_self_add.trans f.tail)) (fun i r p lo hi l => hit ⟨i,r,p,lo,hi,l⟩)

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
