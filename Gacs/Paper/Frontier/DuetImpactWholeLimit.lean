module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactExcludes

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

/-- The last high nonmember on the whole row can lag the
latest protected one by at most 600Q upper dwells. Otherwise
its paid lookback rules out the mandatory intermediate member
on the protected strip. -/
theorem Peak.wholeLimit (peak : Peak (g:=g) j o t q i n)
    (birth : j.startNear o t) (cap : captures j.r j.h o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+20*j.s.high ≤ q)
    (last : b ≤ t) (stock : stocked (g:=g) j o b m) :
    b ≤ q+600*(j.s.Q:Time)*j.s.high := by
  by_contra! late
  rw [mul_assoc] at late
  let price : Time := 560*((j.s.Q:Time)*j.s.high)
  have less : price ≤ b := le_trans (le_trans
    (mul_le_mul_of_nonneg_right (by norm_num : (560:Time) ≤ 600) zero_le) le_add_self) late.le
  obtain ⟨u,finish⟩ := exists_add_of_le less
  unfold price at finish
  rw [add_comm] at finish
  have large := width j
  have hi := oneHigh j
  have reach : q+1 ≤ u := by
    rify at large hi late finish ⊢;linarith only [large,hi,late,finish]
  have start := after.trans (le_self_add.trans reach)
  have cost : b ≤ u+reachSpan j.s := by
    unfold reachSpan
    rw [mul_assoc,finish]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have row := post birth hit last start cost
  have floor : 2*j.s.high ≤ u+3*j.s.high := row.ready.trans le_self_add
  have prior : u+3*j.s.high ≤ b := by
    rify at large hi finish ⊢;linarith only [large,hi,finish]
  obtain ⟨v,_,lo,high,mem⟩ := peak.zone.early cap floor (prior.trans last)
    (fun k close v r => peak.last _ peak.zone k close v ⟨reach.trans (le_self_add.trans r.1),r.2⟩)
  have past : u+j.s.high < v := by
    rify at hi lo ⊢;linarith only [hi,lo]
  refine oldExcludes j row stock.1 stock.2 past mem (.inl ?_)
  unfold oldLag
  rw [show (j.s.Q:Time)*(533*j.s.high) = 533*((j.s.Q:Time)*j.s.high) by ring]
  rify at high finish large hi ⊢;linarith only [high,finish,large,hi]
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

