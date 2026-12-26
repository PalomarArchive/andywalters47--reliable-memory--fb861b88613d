module

public import Debit22.Early

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Debit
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



/-- The charge includes a new launch two dwells after the retiring
read. The selected window need not be the first of the 22 attempts. -/
theorem Launch.price (launch : Launch j o w a) :
    clockDate j.s a (sweepCost j.s+8)+2*j.s.high ≤ w+3000000000000*halfRead j.s := by
  have room : clockDate j.s a (sweepCost j.s+8) ≤ a+2999999998790*halfRead j.s := by
    unfold clockDate halfRead
    rw [←mul_assoc 2999999998790]
    have small : sweepCost j.s+8 ≤ 2999999998790*j.s.Q := by
      have width := stockWidth j
      unfold sweepCost splitSpan
      omega
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast small) zero_le) _
  have last := launch.stop
  have size := Blank.room j
  have pos := Damage.positive j.s
  rify at room last size pos ⊢
  linarith only [room,last,size,pos]

def Beginning (j : MachineStage g) (o : ℤ) (q w : Time) : Prop :=
  w = q+1 ∨ ∃ k u v, q+1 ≤ u ∧ w = u+2*j.s.high ∧ Restart j o k u v

namespace Survey
variable (f : Survey j e c X z x b q n)
include f

theorem force (p : StartPoint j e c z b i) (first : q+1 ≤ w)
    (within : w ≤ b+66000000000000*halfRead j.s)
    (beginning : Beginning j e.x q w) (launch : Launch j e.x w a) :
    Phase.HoldTest.departure j e.x a (clockDate j.s a (sweepCost j.s+8)) := by
  obtain ⟨_,done,ready,ba⟩ := f.charge first within launch
  obtain ⟨k,on,edge⟩ := f.angle p beginning launch done
  have start : z+40*j.s.high+10*j.s.high ≤ a := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans ready
  have cap : clockDate j.s a (sweepCost j.s+8)+900000000001*j.s.high ≤ b+70000000000000*halfRead j.s := by
    have cost := launch.price
    have size := NNReal.coe_nonneg (halfRead j.s)
    have pos := Damage.positive j.s
    have bound := Blank.room j
    rify at cost within pos bound ⊢;linarith only [cost,within,size,pos,bound]
  have recent := f.route.recent.trans (add_le_add_left (le_self_add.trans f.route.gap) _)
  have stop := cap.trans f.budget.1.le
  by_contra no
  obtain ⟨r,after,stamp⟩ := Spring.phaseStamp f.route.owner recent ba f.route.cluster.dry
    start rfl stop (cap.trans f.budget.2) launch.first no on edge
    (fun t date => f.route.reserve t (ready.trans date.1) (date.2.trans stop))
  exact p.blank r after stamp

theorem step (p : StartPoint j e c z b i) (first : q+1 ≤ w)
    (within : w ≤ b+66000000000000*halfRead j.s)
    (beginning : Beginning j e.x q w) {S : Finset ℕ} (old : Records j e.x b q w S) :
    ∃ r T, q+1 ≤ r ∧ Beginning j e.x q r ∧ Records j e.x b q r T ∧
      T.card=S.card+1 ∧ r ≤ w+3000000000000*halfRead j.s := by
  obtain ⟨a,launch⟩ := f.launch first within
  obtain ⟨v,_,last,rows,k,site,u,readAt,_,read,member,gone,ending,flag⟩ :=
    f.force p first within beginning launch
  have event : Loss j e.x k u v := ⟨site,read,member,gone,ending,flag⟩
  have au : a ≤ u := le_self_add.trans readAt.le
  have wu : w ≤ u := le_self_add.trans (launch.start.trans au)
  have room : a+10*j.s.high < u := lt_of_not_ge fun h => launch.quiet k u v au h event
  have paid : Restart j e.x k u v := by
    refine ⟨event,?_⟩
    intro h late early
    exact rows h ⟨(lt_of_add_lt_add_right (room.trans_le early)).le,late.trans_lt read.before⟩
  have stop : u+2*j.s.high ≤ w+3000000000000*halfRead j.s :=
    (add_le_add_left (read.before.le.trans last) _).trans launch.price
  have endAt : v ≤ u+2*j.s.high := read.short.le.trans
    (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)) _)
  have hi : u ≤ b+70000000000000*halfRead j.s := by
    have pos := Damage.positive j.s
    have size := NNReal.coe_nonneg (halfRead j.s)
    rify at within stop pos ⊢
    linarith only [within,stop,pos,size]
  obtain ⟨T,next,card⟩ := f.extend old event wu (first.trans wu) hi endAt
  exact ⟨u+2*j.s.high,T,first.trans (wu.trans le_self_add),
    .inr ⟨k,u,v,first.trans wu,rfl,paid⟩,next,card,stop⟩

theorem exhausted (p : StartPoint j e c z b i) : False := by
  have count (k : ℕ) (bound : k ≤ 22) :
      ∃ w S, q+1 ≤ w ∧ Beginning j e.x q w ∧ Records j e.x b q w S ∧ S.card = k ∧
        w ≤ b+1210*halfRead j.s+(k:Time)*(3000000000000*halfRead j.s) := by
    induction k with
    | zero =>
      refine ⟨q+1,∅,le_rfl,.inl rfl,?_,rfl,f.firstDate.trans le_self_add⟩
      intro k site
      simp at site
    | succ k ih =>
      obtain ⟨w,S,first,beginning,old,num,stop⟩ := ih (by omega)
      have within : w ≤ b+66000000000000*halfRead j.s := by
        have scale : (k:Time) ≤ 21 := by exact_mod_cast (show k ≤ 21 by omega)
        have pay := mul_le_mul_of_nonneg_right scale
          (show 0 ≤ 3000000000000*halfRead j.s from zero_le)
        have size := NNReal.coe_nonneg (halfRead j.s)
        rify at stop pay ⊢;linarith only [pay,stop,size]
      obtain ⟨r,T,lo,prev,new,number,late⟩ := f.step p first within beginning old
      refine ⟨r,T,lo,prev,new,by omega,?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact late.trans (add_le_add_left stop _)
  obtain ⟨_,_,_,_,old,num,_⟩ := count 22 le_rfl
  have cap := f.capacity old
  omega

end Survey
end
end Gacs.Paper.Frontier.Cradle.Glass.Debit
