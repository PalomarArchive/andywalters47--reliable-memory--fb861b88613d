module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactFirst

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

namespace FirstInk
variable {x X : ℤ} {p q : Time} {n : ℕ}

open Ridge Ridge.Barrier
variable {O : ℤ} {D : Bool}


open Stage.RecoveryWindow


open Spread
variable {m : ℕ} {dir : Bool}


namespace Impact
open Seventeen.Locus
variable {O : ℤ} {D : Bool}

/-- Find an actual last-age input to Finish near the last
protected high stock. Only the local 43-grant cone matters. -/
theorem conversion : Conversion := by
  intro g j o t q i n init birth cap peak
  obtain ⟨floor,b,bt,qb,short,mem⟩ := peak.interval init birth cap
  have unit := oneHigh j
  obtain ⟨a,atQ⟩ := exists_add_of_le (show 2000000*j.s.high ≤ q by
    exact (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans floor)
  let r := a+1000000*j.s.high
  let c := r+4*j.s.high
  have price : q = a+2000000*j.s.high := atQ.trans (add_comm _ _)
  have ar : 2*j.s.high ≤ a := by
    rify at price floor unit ⊢;linarith only [price,floor,unit]
  have warm : a+j.s.high < r := by
    unfold r;rify at unit ⊢;linarith only [unit]
  have rq : r+1000000*j.s.high = q := by
    rw [price];unfold r;ring
  have rb : r ≤ b := le_self_add.trans (rq.le.trans qb)
  have late : b ≤ r+11000000000*j.s.high := by
    rify at rq short unit ⊢;linarith only [rq,short,unit]
  have openAt : 2*j.s.high ≤ r := ar.trans le_self_add
  obtain ⟨m,near,l,date,h,old⟩ := peak.zone.shortRoot openAt rb bt late mem
  have visible := peak.inspected near ar
    (le_trans (price.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by norm_num) zero_le))) (add_le_add_right (shortSpan j) _))
    (show a+j.s.high < c from warm.trans_le le_self_add)
    (by unfold c;rify at rq unit ⊢;linarith only [rq,unit])
  have ready : c ≤ l := by
    by_contra! early
    exact (visible l (warm.trans_le date.1) early.le).1.former h.2
  have band := peak.zone.band (n:=m) (by unfold Stage.around at near ⊢;omega)
    openAt (date.2.trans bt)
  have wait : r+j.s.high < c := by
    unfold c;rify at unit ⊢;linarith only [unit]
  obtain ⟨v,span,data⟩ := firstMember band.1 band.2 old h wait ready
    (visible c (warm.trans_le le_self_add) le_rfl).1.former
  refine ⟨m,near,v,span.2.trans (date.2.trans bt),?_,?_,data⟩
  · exact span.2.trans (date.2.trans (short.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le))))
  exact rq.ge.trans (add_le_add (le_self_add.trans span.1) le_rfl)
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

