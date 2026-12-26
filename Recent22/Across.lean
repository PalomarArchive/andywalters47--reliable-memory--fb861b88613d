module

public import Recent22.Route
public import Gacs.Paper.S17.ScarReach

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

theorem stockAcross (area : PaidRow (g:=g) j o a b)
    (past : a+j.s.high < u) (wait : u+31980*j.s.high ≤ b)
    (k : ℕ) (dest : k < j.s.Q) (l : ℕ) (fwd : l ≤ k+60) (rev : k ≤ l+60)
    (base : Twelve.colony (pitch j o l) (atCell j.A ⟨pitch j o l,b⟩).toHead = o)
    (stock : Mature (atCell j.A ⟨pitch j o l,b⟩) 0) :
    ∃ d ∈ Set.Icc u b, Stock j o (pitch j o k) d 72180 := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  let x := pitch j o l
  have here : Seventeen.Locus.residue j.A x b = (l:ℤ) := by
    let f := Seventeen.Locus.residue j.A x b
    have eq : o+(l:ℤ)*j.s.B-f*j.s.B = o := base
    have nz : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
    apply mul_right_cancel₀ nz
    change f*(j.s.B:ℤ) = (l:ℤ)*j.s.B
    linarith only [eq]
  obtain ⟨i,dir,step⟩ := signed_reach (l:ℤ) k
  have path : Seventeen.Locus.Approach j.A o x (pitch j o k) b dir i := by
    refine ⟨base,?_,?_⟩
    · change (o+(k:ℤ)*j.s.B) = (o+(l:ℤ)*j.s.B)+(i:ℤ)*sign dir*j.s.B
      rw [←step]
      ring
    rw [here,step]
    change innerAddr j.s (k:ℤ)
    unfold innerAddr;omega
  have small : i ≤ 60 := by cases dir <;> simp [sign] at step <;> omega
  have charge : oldLag j.s i ≤ 31980*j.s.high := by
    have count : (i:Time) ≤ 60 := by exact_mod_cast small
    unfold oldLag
    have cap : (i:Time)*533 ≤ 31980 := by
      exact le_trans (mul_le_mul_of_nonneg_right count zero_le) (by norm_num)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right cap zero_le
  have size := stockWidth j
  have cost : 25*i ≤ j.s.Q := by omega
  have limit : 0+1203*i ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  obtain ⟨d,date,old,home⟩ := Seventeen.Locus.Approach.stock_endpoint
    (j.table funds) j.orders (realClock j) (actualPurge j)
    (fun y close => (area.check k dest y close).1)
    (fun y close => (area.check k dest y close).2) area.span path cost stock limit past
    ((add_le_add_right charge _).trans wait) le_rfl
  exact ⟨d,date,home,old.live,old.former,old.age.trans (Nat.add_le_add_left (by omega) _)⟩

namespace Route
variable (route : Route j e c X z x b)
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

end Route

end
end Gacs.Paper.Frontier.Cradle.Glass.Recent
