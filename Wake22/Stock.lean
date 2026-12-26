module

public import Wake22.Far
public import Wake22.Threshold

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Shoulder
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 2300000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
namespace Route
variable (route : Route j e c X z x b)
include route

/-- If the strike comes later, there is no local damage capable of
    concealing the physical terminal read at the actual owner. -/
theorem originStock (source : ResetSource j e.x)
    (date : p+50*halfRead j.s = b) (later : 16*b+halfRead j.s < 16*z) :
    ∃ n < j.s.Q, Stock j e.x (pitch j e.x n) p (768*j.s.Q) := by
  have size := Blank.room j
  have pos := Damage.positive j.s
  have gap := route.gap
  have floor : 3*j.s.high ≤ b := by
    rify at pos size gap ⊢
    linarith only [pos,size,gap,NNReal.coe_nonneg c]
  obtain ⟨i,site,addr⟩ := Splice.spot route.owner.1.1
  obtain ⟨_,r,rb,soon,read⟩ :=
    (source x b floor route.owner.1).resolve_left (by
      rintro ⟨Y,q,side,lo,hi,bad⟩
      have reach : j.reach e.x Y := by
        have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
          rw [(limits j.s).1,Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
        apply Damage.in_reach j site
        rw [addr] at side
        omega
      have start : c < q+8*j.s.high := by
        have past := route.late
        rify at past pos lo ⊢;linarith only [past,pos,lo]
      have close := (route.cluster.close
        ⟨reach,start,hi.trans (add_le_add_left route.owner.2.1 _),bad⟩).2.2
      rify at later close pos size hi
      linarith only [later,close,pos,size,hi])
  have cost : c+10*j.s.high+2*j.s.high ≤ p := by
    rify at size pos gap date ⊢
    linarith only [size,pos,gap,date]
  obtain ⟨a,pad⟩ := exists_add_of_le (le_add_self.trans cost)
  rw [add_comm] at pad
  have ready := le_of_add_le_add_right (cost.trans pad.le)
  have pr : p ≤ r := by
    rify at size pos soon date ⊢;linarith only [size,pos,soon,date]
  have fee : r+20*j.s.high ≤ z := by
    rify at size pos later rb ⊢;linarith only [size,pos,later,rb]
  have span : r ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at size pos rb pad date ⊢;linarith only [size,pos,rb,pad,date]
  have bank := route.prePaid ready (rb.le.trans route.owner.2.1) fee span
  obtain ⟨col,views⟩ := bank.check i site x (by rw [addr];simp)
  have state := read.stock
  have budget : r ≤ p+1400*halfRead j.s := by
    rify at date rb size pos ⊢;linarith only [date,rb,size,pos]
  obtain ⟨home,old⟩ := rollbackStock j r col views pad.symm pr budget read.base
    ⟨state.live,state.former,state.age.trans (Nat.add_le_add_left (by decide) _)⟩
  exact ⟨i,site,by rw [←addr];exact ⟨home,old⟩⟩

theorem longEarlier (source : ResetSource j e.x) (room : b+1300*halfRead j.s ≤ e.v)
    (near : b ≤ z+2000000*j.s.high) :
    ∃ p₀ p a w dye, a+584*halfRead j.s = b ∧ w = a+halfRead j.s ∧
      c+10*j.s.high ≤ a ∧ b < a+585*halfRead j.s ∧ w ≤ e.v ∧
      Recent.Earlier j e.x p₀ p a w dye := by
  apply route.earlierFrom near
  intro p pad date
  rcases le_or_gt (16*z) (16*b+halfRead j.s) with close|later
  · exact route.wingStock pad date close room
  exact route.originStock source date later

theorem longEdition
    (seed : Cone.BallotAt j e.x b c e.v a w dye scar)
    (shield : Recent.Shield j e.x c e.v scar)
    (f : Scalar.Symbols j.s) (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree)
    (away : Twenty.outside scar f.val) :
    Edition (g:=g) j e.x (Caller.offset j.s f k) (a+2*j.s.high) w e.v := by
  have mid := (shield.small.2 f away k).1
  obtain ⟨left,right⟩ := reachOffset j.s (Ribbon.receiver305 g).scale (Ribbon.receiver305 g).width
    f k mid
  obtain ⟨inside,safe⟩ := shield.2 f away k
  have quote : b ≤ a+2*j.s.high+585*halfRead j.s :=
    seed.quote.le.trans (add_le_add_left le_self_add _)
  have late (y : ℤ) (near : Near j.s (pitch j e.x (Caller.offset j.s f k)) y 700)
      (q : Time) (later : a+2*j.s.high+3000*(j.s.Q:Time)*j.s.high ≤ q) (done : q ≤ e.v)
      (base : Twelve.colony y (atCell j.A ⟨y,q⟩).toHead = e.x) :
      ¬Mature (atCell j.A ⟨y,q⟩) (15000000*j.s.Q) := by
    obtain ⟨col,see⟩ := seed.columns inside safe y near
    exact LongThreshold.During.threshold route col see quote later done base
  refine ⟨left,right,e.cap.1.2.2,seed.aisle late inside safe,?_,late,
    fun l site => (seed.voted l site).2⟩
  rw [mul_assoc 500]
  exact seed.low.trans (add_le_add_left le_self_add _)

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Shoulder
