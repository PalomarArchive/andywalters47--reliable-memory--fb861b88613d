module

public import Spent21.Capture

/-! A genuine conversion following an occupied capture has a previous
nonmember read. A late read contradicts the last stock date. A nearer
one rewinds to a member of the captured cohort. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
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

open Ridge Ridge.Barrier
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


namespace ReturnWindow
variable (window : ReturnWindow j o h v)
include window

theorem terminalRead (date : c ∈ Set.Ioc h v) (conv : j.physicalConversion o c) :
    ∃ i < j.s.Q, ∃ t, t < c ∧ c < t+j.s.high ∧
      TerminalRead j o (Nineteen.place j.s o i) t c := by
  obtain ⟨i,on,p,sw,step,mem,live,other⟩ := conv
  let x := Nineteen.place j.s o i
  have active : (atCell j.A ⟨x,c⟩).kind.live := by rw [mem.2];trivial
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have floor : 2*j.s.high ≤ c :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 1200) zero_le).trans
      (window.ready.trans date.1.le)
  have guard := strip_test (r:=j.r) (c:=j.c) (M:=j.M) (site:=x) (y:=x)
    rfl rfl rfl (window.clear _ date.2 (date.1.le.trans le_self_add) i on) floor
    le_self_add (by simp [x]) (by simp) (lt_add_of_pos_right _ pos) le_rfl
  have old : j.M.L.present (j.h x p) := (j.ground.letters _ live).1
  obtain ⟨t,pt,lag,soon,eq,call⟩ := observation j.ground.tests j.ground.regular.right
    j.ground.regular.finite sw step old guard.2
  have tc := (lt_add_of_pos_right t (quarter_pos j.s)).trans_le lag
  have same : atCell j.A ⟨x,t⟩ = atCell j.A ⟨x,p⟩ := congrArg (fun z => (j.A.F z).toCell) eq
  have prior : (atCell j.A ⟨x,t⟩).kind.live := by rw [same];exact live
  have no : (atCell j.A ⟨x,t⟩).kind ≠ .member := by rw [same];exact other
  have f : funded j.s := affordable (le_trans (by decide) (Assembly.receiver.room g))
  have motion := (j.table f).switch _ _ (Table.vertical call prior active)
  have finish := motion.resolve_left (fun stay => no (stay.1.trans mem.2))
  change liveFinish (atCell j.A ⟨x,t⟩) (atCell j.A ⟨x,c⟩) at finish
  obtain ⟨age,_,addr,_⟩ := finish_survives finish active
  refine ⟨i,on,t,tc,soon,⟨p,sw,step,pt,eq⟩,lag,call,mem,?_,prior,no,age.ge⟩
  change Twelve.colony x (atCell j.A ⟨x,t⟩).toHead = o
  unfold Twelve.colony
  rw [← addr]
  exact mem.1

theorem noConversion (stock : LastStock (g:=g) j o b v q n) (start : h ≤ b)
    (after : b ≤ w) (row : cohort j.r j.h o w)
    (date : c ∈ Set.Ioc w v) (conv : j.physicalConversion o c) : False := by
  have hw := start.trans after
  obtain ⟨i,on,t,early,_,read⟩ := window.terminalRead ⟨hw.trans_lt date.1,date.2⟩ conv
  let x := Nineteen.place j.s o i
  have member : (atCell j.A ⟨x,w⟩).kind = .member :=
    (row.2 i on).2
  have wt : w < t := by
    by_contra! before
    obtain ⟨p,_,step,pt,eq⟩ := read.prior
    have hold := (throughout j.ground.regular.right step (pt.le.trans before) date.1).trans eq.symm
    have same : atCell j.A ⟨x,w⟩ = atCell j.A ⟨x,t⟩ :=
      congrArg (fun z => (j.A.F z).toCell) hold
    exact read.stock.former ((congrArg (fun z : Cell j.s => z.kind) same).symm.trans member)
  have done := early.le.trans date.2
  have latest : t < q+1 := by
    by_contra! late
    exact stock.stop t ⟨late,done⟩ x read.base
      ⟨read.stock.live,read.stock.former,
        read.stock.age.trans (Nat.add_le_add_left (Nat.zero_le _) _)⟩
  have shortly : t ≤ w+534*(j.s.Q:Time)*j.s.high :=
    latest.le.trans (le_self_add.trans ((stockEnd stock).trans (add_le_add_left after _)))
  let a := w-2*j.s.high
  have floor : 4*j.s.high ≤ w :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 1200) zero_le).trans
      (window.ready.trans hw)
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have shift : a+2*j.s.high = w :=
    tsub_add_cancel_of_le ((mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 4)
      zero_le).trans floor)
  have start : 2*j.s.high ≤ a := by
    rify at floor shift ⊢;linarith only [floor,shift]
  have past : a+j.s.high < w := by
    rify at pos shift ⊢;linarith only [pos,shift]
  have wide : j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast (show 1 ≤ j.s.Q by
      have := (stages j.s).1;omega))
  have span : t ≤ a+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc] at shortly ⊢
    rify at wide shift shortly pos ⊢;linarith only [wide,shift,shortly,pos]
  have surv : Splice.Survey j o a t :=
    fun k site => ⟨window.clear _ done ((hw.trans wt.le).trans le_self_add) k site,start,span⟩
  obtain ⟨col,tests⟩ := surv.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
  have fund : funded j.s := affordable (le_trans (by decide) (Assembly.receiver.room g))
  have budget : 0+15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have bank := Splice.rewind (j.table fund) j.orders col tests span read.base read.stock
    budget wt.le le_rfl
  exact (bank w past le_rfl).1.former member
end ReturnWindow

end
end Gacs.Paper.Frontier.Cradle.Glass
