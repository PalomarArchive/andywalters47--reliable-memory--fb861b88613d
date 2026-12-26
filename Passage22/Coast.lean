module

public import Passage22.Retreat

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

/-- The short clock interval has length 10^19 M, independent of J. -/
def length (s : Level) : Time := 10000000000000000000*halfRead s

theorem large (j : MachineStage g) : 10000000000000000000000000000000000000000*j.s.Q ≤ j.s.U := by
  have hi : 10000000000000000000000000000000000000000 ≤ j.s.plan.R :=
    (by decide : 10000000000000000000000000000000000000000 ≤ Lift21.wideEnough).trans (Assembly.receiver.room g)
  have p : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
  have h := Nat.mul_le_mul_right j.s.Q (hi.trans (Nat.le_mul_of_pos_right _ p))
  unfold Level.U Level.stop Level.growing Level.process
  omega

structure Strip (j : MachineStage g) (o : ℤ) (d w t : Time) : Prop where
  init : j.startBirth
  dry : j.clearBand o d t
  warm : d+10*j.s.high ≤ w
  spent : Spent (g:=g) j o w t
  row : cohort j.r j.h o t

structure Coast (j : MachineStage g) (o : ℤ) (d w t s : Time) : Prop
    extends Strip j o d w t where
  first : w+1000000000000*halfRead j.s ≤ s
  room : s+3*length j.s ≤ t

namespace Coast
variable (f : Coast j o d w t s)
include f

theorem early : w+20000000000*j.s.high ≤ s := by
  have size := Span.wide j
  have pos := Damage.positive j.s
  have first := f.first
  rify at size first pos ⊢
  linarith only [size,first,pos]

theorem tail : s+2*length j.s+100000000000000*j.s.high ≤ t := by
  have space := f.room
  have size := Span.wide j
  have pos := Damage.positive j.s
  unfold length at space ⊢
  rify at space size pos ⊢
  linarith only [space,size,pos]

theorem long (inside : Span.Bulk j.s i) (loss : Debit.Loss j o i u v)
    (prior : s ≤ l) (span : l ≤ u) (done : u ≤ s+2*length j.s) :
    belonging j.A o (pitch j o i) l := by
  have endAt := done.trans (le_self_add.trans f.tail)
  have early := f.early.trans prior
  have short : u ≤ l+(Retreat.cost j.s:Time)*j.s.high := by
    have cap : (Retreat.cost j.s:Time)*j.s.high = 10000000000000000000000000000*halfRead j.s := by
      unfold Retreat.cost halfRead
      rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
    rw [cap]
    unfold length at done
    rify at done prior ⊢
    linarith only [done,prior,NNReal.coe_nonneg (halfRead j.s)]
  refine Retreat.prior loss f.init ⟨fun read a b z => Dawn.actual read a b z,?_⟩ short span ?_
  · intro r date here hot a b ab bu ra br ba
    exact Span.localRate f.dry f.warm f.spent f.row inside (early.trans date.1) (date.2.trans endAt)
      here (by omega) a b ab (bu.trans endAt) ra br ba
  exact Break.pitch_guard f.dry (f.warm.trans (le_self_add.trans early)) endAt i inside.site

end Coast

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
