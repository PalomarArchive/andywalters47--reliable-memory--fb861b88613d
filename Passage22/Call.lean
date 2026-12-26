module

public import Passage22.Pause
public import Passage22.Interrupted
public import Passage22.Ramp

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

def start (s : Level) (a : Time) := a+100000*halfRead s

theorem Coast.awake (f : Coast j o d w t s) (lo : start j.s s ≤ r) (hi : r ≤ t) :
    j.armStart o r := by
  apply j.zero_clear (Sprout.funds j) f.dry _ hi
  have pos := Damage.positive j.s
  have warm := f.warm
  have size := Span.wide j
  have first := f.first
  unfold paidPitch
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  change d+2*j.s.high+810*halfRead j.s ≤ r
  unfold Thrust.start at lo
  rify at warm size pos first lo ⊢
  linarith only [warm,size,pos,first,lo]

theorem Coast.call (f : Coast j o d w t s)
    (sv : start j.s s ≤ v) (stop : v ≤ s+2*length j.s)
    (stamp : switch j.h x r) (st : Seven.nextSwitch j.h x r v)
    (sr : start j.s s ≤ r) (near : v ≤ r+j.s.high)
    (same : j.h x u = j.h x r) (ru : r ≤ u)
    (lag : u+j.s.low/4 ≤ v) (hit : PhysicalRead j.A x u v)
    (now : j.liftOK o a ⟨x,v⟩ k) (past : a < v)
    (old : ∀ l, j.liftOK o a ⟨x,r⟩ l → j.liftPrice (pay j o s r) ⟨x,r⟩ l (j.calls x r))
    (read : ∀ y l, j.liftOK o a ⟨y,u⟩ l → j.liftPrice (pay j o s u) ⟨y,u⟩ l 0) :
    j.liftPrice (pay j o s v) ⟨x,v⟩ k (j.calls x v) := by
  have hi := stop.trans (le_self_add.trans f.tail)
  have act : Control.Follows (j.inputAt x u) (j.data x v) :=
    j.physical (atTime j.h u) x (j.h x v) hit.called
  rcases f.interrupt sv stop lag hit.short.le with jump|⟨z,strip,late⟩
  · have wr : w ≤ r := le_self_add.trans (f.first.trans (le_self_add.trans sr))
    by_cases mem : (headAt j.r j.h ⟨x,v⟩).kind = .member
    · exact Drift.ramp f.spent ⟨wr.trans ru,hit.before.le.trans hi⟩ hit lag mem now past.le jump read
    have deep : ¬j.fresh d v := by
      have warm := f.warm
      have rv := st.1
      have pos := Damage.positive j.s
      unfold Stage.fresh
      push Not
      rify at warm rv pos wr ⊢
      linarith only [warm,rv,pos,wr]
    exact j.lift_broken_arm f.dry deep hi stamp st same lag hit.short.le act now mem jump read
  exact j.lift_intact strip late stamp st same ru lag near act now past
    (f.awake sr (st.1.le.trans hi))
    (fun l ok => j.lift_raise (old l ok) (pay_mono j o s st.1.le))
    (fun y l ok => j.lift_raise (read y l ok) (pay_mono j o s hit.before.le))

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
