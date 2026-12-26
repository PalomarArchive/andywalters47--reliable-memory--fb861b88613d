module

public import Provenance22.Ink

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Provenance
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

/-- The only deep local survey needed before the reset is the
one ending at b itself. The earlier vote is read from coverage. -/
theorem seed (owner : LastOwner (g:=g) j o x b c) (broken : BrokenRow j o d b c)
    (start : d+10*j.s.high+1200*halfRead j.s ≤ b) :
    ∃ a w dye, Post.Seed j o b c a w dye := by
  obtain ⟨a,day⟩ := exists_add_of_le (le_add_self.trans start)
  rw [add_comm] at day
  let v := a+600*halfRead j.s
  let t := a+700*halfRead j.s
  let w := a+167*halfRead j.s
  have pos := Damage.positive j.s
  have wide := Span.wide j
  have early := le_of_add_le_add_right (start.trans day.le)
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 10) zero_le).trans (le_add_self.trans early)
  have span : b ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    exact day.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have src : Survey j o v b := fun i on =>
    ⟨broken.window.clear b owner.2.1 le_self_add i on,
      floor.trans le_self_add,span.trans (add_le_add_left le_self_add _)⟩
  have dist : b = v+600*(j.s.Q:Time)*j.s.high := by
    rw [day];unfold v halfRead;ring
  have prior : v+j.s.high < t := by
    unfold v t
    rify at pos wide ⊢;linarith only [pos,wide]
  have tb : t < b := by
    unfold t
    rify at pos wide day ⊢;linarith only [pos,wide,day]
  have price : b+j.s.high ≤ t+512*j.s.Q*j.s.high := by
    rw [mul_assoc]
    change b+j.s.high ≤ t+512*halfRead j.s
    unfold t
    rify at pos wide day ⊢;linarith only [pos,wide,day]
  obtain ⟨base,old,_⟩ := sourceOfGap (Sprout.funds j) src owner.1 dist prior tb price
  have warm : a+267*j.s.high < w := by
    unfold w
    rify at pos wide ⊢;linarith only [pos,wide]
  have charge : w+oldLag j.s j.s.Q = t := by unfold w t oldLag halfRead;ring
  have area := (Damage.checked_from broken.dry).later early
  have bank := area.paid le_rfl (tb.le.trans owner.2.1) floor (tb.le.trans span)
  refine ⟨a,w,_,area,floor,warm,?_,?_,Duet.paidDated j (Sprout.funds j)
    bank base old warm charge,owner.2.1⟩
  · rw [day];unfold w halfRead;ring
  rw [day];unfold halfRead;ring

/-- Only LastStock and a capture at or after the source are needed.
No assumption about the earlier printed letter is used. -/
theorem middle (init : j.startBirth) (owner : LastOwner (g:=g) j o x b c)
    (stamp : captures j.r j.h o c) (clear : j.clearBand o d c)
    (start : d+10*j.s.high+1200*halfRead j.s ≤ b)
    (past : d+attribSpan j.s+56000010*j.s.high ≤ b)
    (endAt : b+Blank.cycleCost j ≤ c) :
    j.U.L.present (RawPrint j o c) := by
  have home := owner.1.1
  have broken : BrokenRow j o d b c := by
    refine ⟨clear,past,?_⟩
    obtain ⟨k,on,rfl⟩ := Cradle.Splice.spot home
    exact fun _ full => (full k on).1.former home.2
  obtain ⟨a,w,dye,mark⟩ := seed owner broken start
  have long : w+(j.s.compute:Time)*j.s.low ≤ c :=
    (add_le_add (le_self_add.trans mark.date.le) (Blank.clockCost j)).trans endAt
  have row := stamp.1.2.2
  obtain ⟨q,n,stock⟩ := mark.lastStock owner row mark.late
  obtain ⟨k,bk,limit,soon,candidate,full⟩ :=
    mark.settledCandidate init owner row stock long (fun _ => broken.reserve)
  have budget : k ≤ b+j.s.next.high := by
    have price := Blank.duration j
    have fee := Blank.reserveCost j
    have pos := Thrust.positive j
    refine (limit.trans (stockEnd stock)).trans (add_le_add_right ?_ _)
    rw [mul_assoc]
    change 534*halfRead j.s ≤ j.s.next.high
    rify at pos price fee ⊢;linarith only [pos,price,fee]
  obtain ⟨u,bu,uk,cap⟩ := relativeCapture owner bk budget candidate full
  exact stock_occupied past clear stamp home stock bu (uk.trans_lt (soon.trans_le long)) cap

end
end Gacs.Paper.Frontier.Cradle.Glass.Provenance
