module

public import Recent22.Remote
public import Recent22.Earlier
public import Recent22.Keep

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recent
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

theorem computeFee (j : MachineStage g) : 2000*halfRead j.s < (j.s.compute:Time)*j.s.low := by
  let M := (j.s.Q:Time)*j.s.high
  have big := stockWidth j
  have large : 400000000 ≤ j.s.plan.R :=
    Stage.Pending.room_of_width j.s (Ribbon.receiver305 g).margins.smallGap
  have cap : 3000*j.s.Q < j.s.compute := by
    have p := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    apply Nat.mul_lt_mul_of_pos_right _ (by omega)
    exact lt_of_lt_of_le (show 3000 < j.s.plan.R by omega)
      ((Nat.le_mul_of_pos_left _ j.s.plan.positive).trans (Nat.le_mul_of_pos_right _ p))
  have fee : 2000*M < (j.s.compute:Time)*j.s.low := by
    calc
      _ = 1000*(j.s.Q:Time)*(2*j.s.high) := by unfold M;ring
      _ ≤ 1000*(j.s.Q:Time)*(3*j.s.low) := mul_le_mul_of_nonneg_left
        (limits j.s).2.2.2.2 zero_le
      _ = ((3000*j.s.Q:ℕ):Time)*j.s.low := by push_cast;ring
      _ < _ := mul_lt_mul_of_pos_right (Nat.cast_lt.mpr cap) (limits j.s).2.2.1
  exact fee

theorem Route.beforeVote (route : Route j e c X z x b) (scar : Fin 2 → ℕ)
    (early : b ≤ z+540*halfRead j.s) (read : TerminalRead j e.x x r b)
    (rb : r < b) (soon : b < r+j.s.high) : ∃ a w dye, BallotAt j e.x b c e.v a w dye scar := by
  have pos := Damage.positive j.s
  have size := Glass.Barrier.huge j
  have far := route.far
  have anchor := route.anchor
  obtain ⟨i,on,safe,d,lo,dr,old⟩ := route.transferred read rb soon
  have cd : c ≤ d := by
    rify at pos far anchor lo soon ⊢;linarith only [pos,far,anchor,lo,soon]
  have long := route.remote on safe cd (dr.trans rb.le) old
  obtain ⟨a,quote⟩ := exists_add_of_le (show 1300*halfRead j.s ≤ b from
    (mul_le_mul_of_nonneg_right (by norm_num : (1300:Time) ≤ 1000000000) zero_le).trans
      (le_add_self.trans (long.le.trans (dr.trans rb.le))))
  rw [add_comm] at quote
  let w := a+167*halfRead j.s
  let p := a+700*halfRead j.s
  have date : p+600*halfRead j.s = b := by unfold p;rw [quote];ring
  have fee : w+oldLag j.s j.s.Q = p := by unfold p w oldLag halfRead;ring
  have paid : c+900000000*halfRead j.s ≤ a := by
    rify at pos size long dr rb quote ⊢;linarith only [pos,size,long,dr,rb,quote]
  have ap : a ≤ p := le_self_add
  have wp : w ≤ p := le_self_add.trans fee.le
  have pd : p ≤ d := by
    rify at pos size lo soon date ⊢;linarith only [pos,size,lo,soon,date]
  have stop := pd.trans (dr.trans (rb.le.trans route.owner.2.1))
  have space : p+20*j.s.high ≤ z := by
    rify at pos size date early ⊢;linarith only [pos,size,date,early]
  have window := route.preWindow (paid.trans ap) stop space
  obtain ⟨base,mature⟩ := route.remoteStock on safe (paid.trans ap) pd (dr.trans rb.le) date old
  have start : c+2*j.s.high ≤ a := by
    rify at pos size paid ⊢;linarith only [pos,size,paid]
  have floor : 2*j.s.high ≤ a := le_add_self.trans start
  have warm : a+267*j.s.high < w := by
    unfold w
    rify at size pos ⊢;linarith only [size,pos]
  have span : p ≤ a+reachSpan j.s := by
    rw [show reachSpan j.s = 10000000*halfRead j.s by unfold reachSpan halfRead;ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have bank : PaidRow (g:=g) j e.x a p := by
    have cl := route.earlyFloor
    obtain ⟨l,eq⟩ := exists_add_of_le (show 2*j.s.high ≤ c from
      (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4) zero_le).trans cl.le)
    rw [add_comm] at eq
    have dry := (route.cluster.pre stop space).dry eq.symm le_rfl
    apply (checked_from dry).paid _ le_rfl floor span
    rify at size pos paid eq ⊢;linarith only [size,pos,paid,eq]
  have voted := Duet.paidDated j (Sprout.funds j) bank base mature warm fee
  have prior : Earlier j e.x (c+900000000*halfRead j.s) p a w
      (atCell j.A ⟨pitch j e.x i,p⟩).color := ⟨window,paid,warm,voted,paidWatch bank wp voted,wp⟩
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

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
