module

public import Blank22.Prefix

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Blank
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
open Recent

namespace Early
variable (route : Early j e c X z x b)
include route

theorem write (strike : c+110*cycleCost j < z) (shield : Shield j e.x c e.v scar) (stop : w ≤ e.v)
    (warm : a+j.s.high < w) (start : z+1000*j.s.high ≤ w)
    (voted : Splice.Voted j e.x a w dye) : Duet.Letters (g:=g) j e.x w (inkAt j e.x w) scar := by
  have late := fun i site => (voted i site).2
  rcases Post.latePivot route.cluster stop warm voted with line|⟨u,after,early,lo,sheet⟩
  · obtain ⟨v,u,p,win⟩ := route.beforeStrike strike (start.trans stop)
    exact Post.split route.cluster shield.small win stop start line late
  refine Impact.readTwo (dye:=dye) (r:=0) (s:=1) (by decide) ?_
  intro i site l _
  exact ⟨_,Post.latePass route.cluster stop after early sheet late
    (fun k on => (lo k on).trans_le (Nat.le_add_right _ _)) site⟩


theorem afterVote (strike : c+110*cycleCost j < z) (shield : Shield j e.x c e.v scar)
    (late : z+540*halfRead j.s ≤ b) (read : TerminalRead j e.x x r b)
    (rb : r < b) (soon : b < r+j.s.high) : ∃ a w dye, BallotAt j e.x b c e.v a w dye scar := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  obtain ⟨a,quote⟩ := exists_add_of_le (show 535*halfRead j.s ≤ b from
    (mul_le_mul_of_nonneg_right (by norm_num : (535:Time) ≤ 540) zero_le).trans
      (le_add_self.trans late))
  rw [add_comm] at quote
  let w := a+halfRead j.s
  let p := a+534*halfRead j.s
  have date : p+halfRead j.s = b := by unfold p;rw [quote];ring
  have fee : w+oldLag j.s j.s.Q = p := by unfold p w oldLag halfRead;ring
  have low : z+50*j.s.high ≤ a := by
    rify at pos size late quote ⊢;linarith only [pos,size,late,quote]
  have floor : 2*j.s.high ≤ a :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans low)
  have warm : a+267*j.s.high < w := by
    unfold w
    rify at size pos ⊢;linarith only [size,pos]
  have start : z+1000*j.s.high ≤ w := by
    unfold w
    rify at low pos size ⊢;linarith only [low,pos,size]
  have cost : a+2*j.s.high ≤ p := by
    unfold p
    rify at size pos ⊢;linarith only [size,pos]
  obtain ⟨u,pad⟩ := exists_add_of_le (le_add_self.trans cost)
  rw [add_comm] at pad
  have au := le_of_add_le_add_right (cost.trans pad.le)
  have pr : p ≤ r := by
    rify at size pos soon date ⊢;linarith only [size,pos,soon,date]
  have span : r ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at size pos rb quote ⊢;linarith only [size,pos,rb,quote]
  have bank := route.area.paid (low.trans au) (rb.le.trans route.owner.2.1) (floor.trans au)
    (span.trans (add_le_add_left au _))
  obtain ⟨i,site,addr⟩ := Splice.spot read.member
  obtain ⟨col,views⟩ := bank.check i site x (by rw [addr];simp)
  have state := read.stock
  have budget : r ≤ p+600*halfRead j.s := by
    rify at date rb size pos ⊢;linarith only [date,rb,size,pos]
  obtain ⟨base,old⟩ := rollbackStock j r col views pad.symm pr budget read.base
    ⟨state.live,state.former,state.age.trans (Nat.add_le_add_left (by decide) _)⟩
  have cover := route.area.paid low (pr.trans (rb.le.trans route.owner.2.1)) floor (pr.trans span)
  have voted := Duet.paidDated j (Sprout.funds j) cover base old warm fee
  have wb : w ≤ b := (le_self_add.trans fee.le).trans (le_self_add.trans date.le)
  have stop := wb.trans route.owner.2.1
  have ink := route.write strike shield stop ((add_le_add_right (le_mul_of_one_le_left zero_le
    (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm) start voted
  refine ⟨a,w,_,?_,warm,?_,?_,stop,voted,paidWatch cover (le_self_add.trans fee.le) voted,ink,?_⟩
  · exact route.anchor.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans low)
  · exact add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
  · rw [quote];exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  intro k _ q when home
  have l := when.1
  unfold w at l
  refine (route.owner.1.2 _ q when.2 ?_ home).elim
  rw [mul_assoc]
  change b ≤ q+600*halfRead j.s
  rify at l quote size pos ⊢;linarith only [l,quote,size,pos]

end Early


end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
