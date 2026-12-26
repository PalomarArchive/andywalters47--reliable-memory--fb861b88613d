module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactSteady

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

open Spine.Passage.Chain

/-- A long delay after an interrupted print forces a full earlier
patient row, young enough to trigger the real decoder. -/
theorem earlier : PostEarly := by
  intro g j o y t z p a w d i m init birth cap hit peak P after long
  obtain ⟨q,n,lo,qt,site,stock,spent⟩ := peak.finalStock
  have hi := peak.wholeLimit birth cap hit ((P.late after).trans
    (le_self_add.trans P.paid)) qt stock
  obtain ⟨stamp,_,margin⟩ := charges P lo hi
  have wq : w ≤ q := le_self_add.trans stamp
  have pos := positive j
  have paid : z+23*j.s.high ≤ w := by
    have size := width j
    rw [mul_assoc] at after
    rify at pos size after ⊢;linarith only [pos,size,after]
  have area := afterCoverage (a:=q+1) birth hit (paid.trans (wq.trans le_self_add))
  have ample : 4*j.s.high ≤ q+1 :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 23) zero_le)
      (le_add_self.trans (paid.trans (wq.trans le_self_add)))
  have W : Extended (g:=g) j o (q+1) t := by
    refine ⟨area,(cap.2.1 t le_rfl le_self_add).1.cohort,ample,spent,margin.le.trans long,?_⟩
    intro v range x home
    obtain ⟨k,on,rfl⟩ := Cradle.Splice.spot home
    have prior := range.2.trans_lt margin
    exact (postYoung P birth hit after (wq.trans (le_self_add.trans range.1))
      (prior.le.trans long) prior on home).trans_le (by have := Cradle.Glass.half j.s;omega)
  obtain ⟨v,first,last,row⟩ := Spine.Passage.Chain.body W
  obtain ⟨k,on,young⟩ := steadySide init birth hit P after lo hi site stock W
    first (le_self_add.trans last)
  have soon := last.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num) zero_le) _).trans_lt margin)
  exact settleAfter P birth hit after (wq.trans (le_self_add.trans (le_self_add.trans first)))
    (soon.le.trans long) soon row on young

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

