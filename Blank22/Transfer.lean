module

public import Blank22.Clock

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

theorem transferred (read : TerminalRead j e.x x r b)
    (rb : r < b) (soon : b < r+j.s.high) :
    ∃ i < j.s.Q, 30*(j.s.B:ℤ) ≤ |X-pitch j e.x i| ∧
      ∃ d, r ≤ d+31980*j.s.high ∧ d ≤ r ∧ Stock j e.x (pitch j e.x i) d 72180 := by
  have pos := Damage.positive j.s
  have far := route.far
  obtain ⟨a,date⟩ := exists_add_of_le (show 50000*j.s.high ≤ b from
    (mul_le_mul_of_nonneg_right (by norm_num : (50000:Time) ≤ 2000000) zero_le).trans
      (le_add_self.trans far))
  rw [add_comm] at date
  have low : z+50*j.s.high ≤ a := by
    rify at pos far date ⊢;linarith only [pos,far,date]
  have floor : 2*j.s.high ≤ a := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 50) zero_le).trans (le_add_self.trans low)
  have span : r ≤ a+reachSpan j.s := by
    apply le_trans _ (add_le_add_right (Impact.shortSpan j) _)
    rify at rb date pos ⊢;linarith only [rb,date,pos]
  have area := route.area.paid low (rb.le.trans route.owner.2.1) floor span
  have enough : a+j.s.high+31980*j.s.high < r := by
    rify at pos soon date ⊢;linarith only [pos,soon,date]
  obtain ⟨u,eq⟩ := exists_add_of_le (le_add_self.trans enough.le)
  rw [add_comm] at eq
  have past := lt_of_add_lt_add_right (enough.trans_eq eq)
  obtain ⟨l,site,addr⟩ := Splice.spot read.member
  obtain ⟨k,on,safe,fwd,rev⟩ := shortBridge j e.x X l site
  have base := read.base
  have state := read.stock
  rw [addr] at base state
  obtain ⟨d,range,old⟩ := stockAcross area past eq.ge k on l rev fwd base state
  exact ⟨k,on,safe,d,eq.le.trans (add_le_add_left range.1 _),range.2,old⟩

theorem remoteStock (on : i < j.s.Q) (safe : 30*(j.s.B:ℤ) ≤ |X-pitch j e.x i|)
    (past : c+900000000*halfRead j.s ≤ p)
    (pd : p ≤ d) (db : d ≤ b) (date : p+600*halfRead j.s = b)
    (old : Stock j e.x (pitch j e.x i) d 72180) :
    Twelve.colony (pitch j e.x i) (atCell j.A ⟨pitch j e.x i,p⟩).toHead = e.x ∧
    Mature (atCell j.A ⟨pitch j e.x i,p⟩) (768*j.s.Q) := by
  have size := Glass.Barrier.huge j
  have pos := Damage.positive j.s
  have low : c+2*j.s.high ≤ p := by
    rify at size pos past ⊢;linarith only [size,pos,past]
  obtain ⟨u,pad⟩ := exists_add_of_le (le_add_self.trans low)
  rw [add_comm] at pad
  have cu := le_of_add_le_add_right (low.trans pad.le)
  have floor := (mul_le_mul_of_nonneg_right
    (by norm_num : (2:Time) ≤ 4) zero_le).trans (route.earlyFloor.le.trans cu)
  have clear := (route.cluster.columns pad.symm (le_self_add.trans low) i on safe).inside
    le_rfl (db.trans route.owner.2.1)
  exact rollbackStock j d (j.quiet_column clear floor)
    (fun _ when => j.quiet_see clear floor when.1 when.2) pad.symm pd
    (db.trans date.ge) old.home old.old


end Early
end
end Gacs.Paper.Frontier.Cradle.Glass.Blank
