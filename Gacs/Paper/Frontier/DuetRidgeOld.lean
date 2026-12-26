module

public import Gacs.Paper.Frontier.DuetRidgeGoal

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

variable {y : ℤ} {l : Fin 3}
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

theorem home (r : Patch (g:=g) j o X a w t)
    (near : Near j.s X x 700) (range : q ∈ Set.Icc w t)
    (whole : Seventeen.Locus.Column.unbroken j.A x w q)
    (live : (atCell j.A ⟨x,q⟩).kind.live) :
    Twelve.colony x (atCell j.A ⟨x,q⟩).toHead = o := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  obtain ⟨c,_,line,own⟩ := r.sc x near
  have together : Seventeen.Locus.Column.unbroken j.A x a q := by
    intro τ atT sw
    rcases le_or_gt τ w with h|h
    · exact line τ ⟨atT.1.le,h⟩
    exact whole τ ⟨h,atT.2⟩ sw
  have seen : presentResidue j.A x q (index (atCell j.A ⟨x,q⟩).toHead) := ⟨live,rfl⟩
  have h := ((c.short range.2).preserved (j.table funds) together r.start range.1 le_rfl seen).2
  unfold Twelve.colony at own ⊢
  rwa [←h]

theorem memberHome (r : Patch (g:=g) j o X a w t)
    (near : Near j.s X x 700) (range : q ∈ Set.Icc w t)
    (whole : Seventeen.Locus.Column.unbroken j.A x w q)
    (yes : belonging j.A O x q) : O = o := by
  have live : (atCell j.A ⟨x,q⟩).kind.live := by rw [yes.2];trivial
  exact yes.1.symm.trans (((Twelve.placed x _ (j.data x q).core.property).1 yes.2).symm.trans
    (home r near range whole live))

theorem oldHome (r : Patch (g:=g) j o X a w t)
    (near : Near j.s X x 700) (range : q ∈ Set.Icc w t)
    (stock : Mature (atCell j.A ⟨x,q⟩) (15000000*j.s.Q)) :
    Twelve.colony x (atCell j.A ⟨x,q⟩).toHead = o := by
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have fee : 15000000*j.s.Q ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits=846302829 by decide]
    omega
  have full := ((r.sc x near).1.short range.2).old_unbroken (j.table funds) j.orders
    (range.2.trans r.span) stock fee
  apply home r near range _ stock.live
  intro τ atT
  exact full τ ⟨(le_self_add.trans r.start.le).trans_lt atT.1,atT.2⟩

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

