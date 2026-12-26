module

public import Cover21.Read

/-! A member at the early date rules out an immediately pending conversion.
An old surviving source in the next two million Q dwells would rewind to
a nonmember at that same pitch on the early row. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Gap15 Seventeen.Locus
open Gacs.Paper.Uniform
open scoped Classical
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 6000

variable {g : Goal} {j : MachineStage g} {o : ℤ} {d w v c t : Time}

theorem EarlyWindow.delay (window : EarlyWindow j o d w v)
    (date : c ∈ Set.Ioc w v) {i : ℕ} (on : i < j.s.Q)
    (early : t < c) (lag : c < t+j.s.high)
    (read : TerminalRead j o (Nineteen.place j.s o i) t c) :
    w+2000000*(j.s.Q:Time)*j.s.high < c := by
  let x := Nineteen.place j.s o i
  have member : (atCell j.A ⟨x,w⟩).kind = .member :=
    ((window.warm w ⟨le_rfl,le_self_add⟩).1.cohort.2 i on).2
  have wt : w < t := by
    by_contra! before
    obtain ⟨p,_,step,pt,eq⟩ := read.prior
    have hold := (throughout j.ground.regular.right step (pt.le.trans before) date.1).trans eq.symm
    have same : atCell j.A ⟨x,w⟩ = atCell j.A ⟨x,t⟩ :=
      congrArg (fun z => (j.A.F z).toCell) hold
    exact read.stock.former ((congrArg (fun z : Cell j.s => z.kind) same).symm.trans member)
  by_contra! shortly
  let a := w-2*j.s.high
  have floor := window.ready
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
    apply early.le.trans
    unfold reachSpan
    rw [mul_assoc] at shortly ⊢
    rify at wide shift shortly pos ⊢;linarith only [wide,shift,shortly,pos]
  have surv : Splice.Survey j o a t :=
    fun k site => ⟨window.deep (date.1.trans lag) (early.le.trans date.2) k site,start,span⟩
  obtain ⟨col,tests⟩ := surv.site (l:=(i:ℤ)) (by unfold innerAddr;omega)
  have fund : funded j.s := affordable (le_trans (by decide) (Assembly.receiver.room g))
  have budget : 0+15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have bank := Splice.rewind (j.table fund) j.orders col tests span read.base read.stock
    budget wt.le le_rfl
  exact (bank w past le_rfl).1.former member

end
end Gacs.Paper.Frontier.Cradle.Glass
