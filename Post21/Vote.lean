module

public import Post21.Keep
public import Gacs.Paper.Frontier.DuetPaidDated
public import Gacs.Paper.Frontier.DuetImpactBack

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Post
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


variable {e : j.New} {d : Time} {scar : Fin 2 → ℕ}

namespace Route
variable (route : Route j e c X z x b)
include route

theorem read (restart : ResetOrigin j e) :
    ∃ r, r < b ∧ b < r+j.s.high ∧ TerminalRead j e.x x r b := by
  have pos := Damage.positive j.s
  have scale := Glass.Barrier.huge j
  have late := route.far
  have older := route.anchor
  have floor : 3*j.s.high ≤ b :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans
      ((route.cluster.old_enough route.init route.last).le.trans route.late.le)
  rcases restart.1 x b floor route.owner.1 with ⟨Y,p,site,lo,hi,bad⟩|⟨_,seen⟩
  · obtain ⟨k,on,addr⟩ := Cradle.Splice.spot route.owner.1.1
    have reach : j.reach e.x Y := by
      rw [addr] at site
      have width : (210:ℤ)*j.s.B ≤ j.s.next.B := by
        rw [(limits j.s).1,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (stages j.s).1) (by positivity)
      exact in_reach (y:=Y) j on (by omega)
    have head : c < p+8*j.s.high := by
      rify at pos scale late older lo ⊢;linarith only [pos,scale,late,older,lo]
    have close := (route.cluster.close
      ⟨reach,head,hi.trans (add_le_add_left route.owner.2.1 _),bad⟩).2.1
    rify at pos scale late lo close;linarith only [pos,scale,late,lo,close]
  exact seen

theorem stock (read : TerminalRead j e.x x r b) (rb : r < b) (soon : b < r+j.s.high)
    (date : p+500*halfRead j.s = b) :
    Twelve.colony x (atCell j.A ⟨x,p⟩).toHead = e.x ∧
    Mature (atCell j.A ⟨x,p⟩) (768*j.s.Q) := by
  let u := p-2*j.s.high
  have pos := Damage.positive j.s
  have wide := Glass.Barrier.huge j
  have far := route.far
  have pay : z+50*j.s.high+2*j.s.high ≤ p := by
    rify at far date pos wide ⊢;linarith only [far,date,pos,wide]
  have pad : u+2*j.s.high = p := tsub_add_cancel_of_le (le_add_self.trans pay)
  have after := le_of_add_le_add_right (pay.trans pad.ge)
  have floor : 2*j.s.high ≤ u := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans after)
  have span : r ≤ u+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    rify at wide pad date pos rb ⊢;linarith only [date,pad,wide,pos,rb]
  have past : u+j.s.high < p := by
    rify at pos pad ⊢;linarith only [pos,pad]
  have pr : p ≤ r := by
    rify at soon date pos wide ⊢;linarith only [soon,date,pos,wide]
  have area := route.area.paid after (rb.le.trans route.owner.2.1) floor span
  obtain ⟨i,site,addr⟩ := Cradle.Splice.spot read.member
  obtain ⟨col,views⟩ := area.check i site x (by rw [addr];simp)
  have law := j.table (Sprout.funds j)
  have state := read.stock
  have stays := col.old_unbroken law j.orders span state (Nat.zero_le _)
  have idx := col.preserved law stays past pr le_rfl
    (show presentResidue j.A x r (index (atCell j.A ⟨x,r⟩).toHead) from ⟨state.live,rfl⟩)
  obtain ⟨h⟩ := col.lifetime (z':=⟨x,r⟩) pr
    (fun w k => col.old_live stays (past.trans_le k.1) k.2 law state.live)
    past le_rfl (views _ ⟨le_self_add.trans past.le,pr⟩) span
  have prev := h.older_role law state
  have count := priceSpan h 500 (by rw [Nat.cast_ofNat,mul_assoc];exact rb.le.trans date.ge)
  have cost := (Cradle.Splice.meter j (Sprout.funds j) h state.former).2.1
  refine ⟨?_,prev.live,prev.former,?_⟩
  · unfold Twelve.colony
    rw [idx.2]
    exact read.base
  change 132*(atCell j.A ⟨x,r⟩).age.val ≤
    132*(atCell j.A ⟨x,p⟩).age.val + h.n + 132 at cost
  have age : j.s.U-1 ≤ (atCell j.A ⟨x,r⟩).age.val+0 := state.age
  change j.s.U-1 ≤ (atCell j.A ⟨x,p⟩).age.val + 768*j.s.Q
  change 2*h.n ≤ 3*(500+1)*j.s.Q at count
  have := stockWidth j
  omega

theorem vote (restart : ResetOrigin j e) :
    ∃ a w dye, b = a+1200*halfRead j.s ∧ w+1033*halfRead j.s = b ∧
      Splice.Voted j e.x a w dye := by
  obtain ⟨r,rb,soon,read⟩ := route.read restart
  have pos := Damage.positive j.s
  have wide := Glass.Barrier.huge j
  have far := route.far
  obtain ⟨a,ad⟩ := exists_add_of_le (show 1200*halfRead j.s ≤ b from
    (mul_le_mul_of_nonneg_right (by norm_num : (1200:Time) ≤ 2000) zero_le).trans
      (le_add_self.trans far))
  rw [add_comm] at ad
  let w := a+167*halfRead j.s
  let p := a+700*halfRead j.s
  have date : p+500*halfRead j.s = b := by unfold p;rw [ad];ring
  have wd : w+1033*halfRead j.s = b := by unfold w;rw [ad];ring
  obtain ⟨base,old⟩ := route.stock read rb soon date
  have low : z+50*j.s.high ≤ a := by
    rify at pos wide far ad ⊢;linarith only [pos,wide,far,ad]
  have floor : 2*j.s.high ≤ a := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans low)
  have span : p ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bank := route.area.paid low ((le_self_add.trans date.le).trans route.owner.2.1) floor span
  have warm : a+267*j.s.high < w := by
    unfold w
    rify at pos wide ⊢;linarith only [pos,wide]
  have charge : w+oldLag j.s j.s.Q = p := by unfold w p oldLag halfRead;ring
  exact ⟨a,w,_,ad,wd,Duet.paidDated j (Sprout.funds j) bank base old warm charge⟩

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Post
