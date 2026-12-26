module

public import Gacs.Paper.Frontier.DuetPaidBirth

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading
set_option maxRecDepth 3800
set_option maxHeartbeats 2300000
open Loading.Adj Caller.Field Live.Parity.Height Live.Recover
namespace Duet
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

open Legal Live.Parity

variable {s : Six.Schedule (completed e).window} {d f : ℕ}
variable {scar : Fin 2 → ℕ}

open Seventeen.Locus Gap15 Cradle.Splice

open Stage.Doom
variable {a b c w z : Time}

open Cradle Cradle.Glass Ribbon Start.LiftSlot RS
variable {o : ℤ} {dye : Bool}

theorem PaidRow.site (paid : PaidRow (g:=g) j o a b) {l : ℤ} (inner : innerAddr j.s l) :
    Seventeen.Locus.Column j.A (o+l*j.s.B) a b ∧ ∀ v ∈ Set.Icc a b, viewed j.A (o+l*j.s.B) v := by
  have same : o+l*j.s.B = pitch j o l.toNat := by
    rw [Cradle.Splice.pitch,Nineteen.place,Int.toNat_of_nonneg inner.1]
  exact paid.check l.toNat (by unfold innerAddr at inner;omega) _
    (by rw [same,sub_self,abs_zero,mul_zero];omega)

theorem PaidRow.short (paid : PaidRow (g:=g) j o a b) (last : t ≤ b) :
    PaidRow (g:=g) j o a t := by
  refine ⟨paid.ready,last.trans paid.span,?_⟩
  intro i inside y near
  obtain ⟨col,view⟩ := paid.check i inside y near
  exact ⟨col.short last,fun v seen => view v ⟨seen.1,seen.2.trans last⟩⟩

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

