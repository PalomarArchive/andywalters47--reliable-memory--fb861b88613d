module

public import Blank22.After
public import Blank22.Transfer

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

theorem beforeVote (strike : c+110*cycleCost j < z) (scar : Fin 2 → ℕ)
    (early : b ≤ z+540*halfRead j.s) (read : TerminalRead j e.x x r b)
    (rb : r < b) (soon : b < r+j.s.high) : ∃ a w dye, BallotAt j e.x b c e.v a w dye scar := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have long := route.ownerCost strike
  have cover := reserveCost j
  obtain ⟨i,on,safe,d,lo,dr,old⟩ := route.transferred read rb soon
  obtain ⟨a,quote⟩ := exists_add_of_le (show 1300*halfRead j.s ≤ b by
    rify at pos size long cover ⊢;linarith only [pos,size,long,cover,NNReal.coe_nonneg c])
  rw [add_comm] at quote
  let w := a+167*halfRead j.s
  let p := a+700*halfRead j.s
  have date : p+600*halfRead j.s = b := by unfold p;rw [quote];ring
  have fee : w+oldLag j.s j.s.Q = p := by unfold p w oldLag halfRead;ring
  have paid : c+900000000*halfRead j.s ≤ a := by
    rify at pos size long cover quote ⊢;linarith only [pos,size,long,cover,quote]
  have past : c+101*cycleCost j ≤ a := by
    rify at pos size long cover quote ⊢;linarith only [pos,size,long,cover,quote]
  have ap : a ≤ p := le_self_add
  have wp : w ≤ p := le_self_add.trans fee.le
  have pd : p ≤ d := by
    rify at pos size lo soon date ⊢;linarith only [pos,size,lo,soon,date]
  have stop := pd.trans (dr.trans (rb.le.trans route.owner.2.1))
  have space : p+20*j.s.high ≤ z := by
    rify at pos size date early ⊢;linarith only [pos,size,date,early]
  obtain ⟨p₀,_,_,p₀a,window⟩ := route.window past ap stop space
  obtain ⟨base,mature⟩ := route.remoteStock on safe (paid.trans ap) pd (dr.trans rb.le) date old
  have start : c+10*j.s.high ≤ a := by
    rify at pos size paid ⊢;linarith only [pos,size,paid]
  have warm : a+267*j.s.high < w := by
    unfold w
    rify at size pos ⊢;linarith only [size,pos]
  have span : p ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bank := route.prePaid start stop space span
  have voted := Duet.paidDated j (Sprout.funds j) bank base mature warm fee
  have prior : Earlier j e.x p₀ p a w
      (atCell j.A ⟨pitch j e.x i,p⟩).color := ⟨window,p₀a,warm,voted,paidWatch bank wp voted,wp⟩
  refine ⟨a,w,_,le_self_add.trans start,warm,?_,quote.le,wp.trans stop,voted,prior.seen,prior.ink,?_⟩
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  intro k site q when home
  rcases le_total q p with pre|post
  · have short : p < w+(j.s.compute:Time)*j.s.low := by
      have price := computeFee j
      unfold w p
      rify at pos size price ⊢;linarith only [pos,size,price]
    exact prior.young when.1 pre (pre.trans_lt short) site home
  refine (route.owner.1.2 _ q when.2 ?_ home).elim
  rw [mul_assoc]
  exact date.ge.trans (add_le_add_left post _)


theorem keep (shield : Shield j e.x c e.v scar)
    (vote : BallotAt j e.x b c e.v a w dye scar) : Sealed (g:=g) j e scar := by
  obtain ⟨s,date⟩ := route.resetDate
  have clock := route.clock date
  have letters := vote.letters clock route.owner (Route.now e) shield (route.short clock)
  exact from_vote route.owner vote.ready vote.quote vote.stop vote.seen letters

theorem impression (restart : ResetOrigin j e) (dry : DrySpent j e.x e.v) :
    sealedRead (g:=g) j e := by
  intro scar fits
  obtain ⟨r,rb,soon,read⟩ := route.read restart
  have strike := route.afterBreak dry rb soon read
  have shield := route.collar fits
  rcases le_total (z+540*halfRead j.s) b with late|early
  · obtain ⟨a,w,dye,vote⟩ := route.afterVote strike shield late read rb soon
    exact route.keep shield vote
  obtain ⟨a,w,dye,vote⟩ := route.beforeVote strike scar early read rb soon
  exact route.keep shield vote

end Early
end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
