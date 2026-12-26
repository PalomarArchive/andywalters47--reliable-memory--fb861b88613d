module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactPrices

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

/-- Recover the age near the last stock point from the actual
short grant history. The proof sees no pre-strike data. -/
theorem freshSide (init : j.startBirth) (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (P : Poll (g:=g) j o z p a w dye)
    (after : z+600*(j.s.Q:Time)*j.s.high ≤ w)
    (lo : p ≤ q) (hi : q ≤ p+600*(j.s.Q:Time)*j.s.high)
    (stock : stocked (g:=g) j o q n) (first : q ≤ v)
    (endAt : v ≤ q+9000000000*j.s.high) (last : v ≤ t)
    (on : i < j.s.Q) (close : |(i:ℤ)-n| ≤ 64)
    (mem : belonging j.A o (pitch j o i) v) : posAge j (pitch j o i) v ≤ 1000000000000 := by
  obtain ⟨stamp,limit,ready⟩ := charges P lo hi
  have bill : q+9000000000*j.s.high < w+(j.s.compute:Time)*j.s.low :=
    lt_of_le_of_lt (add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le)) ready
  have warm : 2*j.s.high ≤ w := P.floor.trans (le_self_add.trans_eq P.warm)
  have ok : 100000*j.s.high ≤ q := (mul_le_mul_of_nonneg_right
    (by norm_num : (100000:Time) ≤ 100002) zero_le).trans (le_add_self.trans stamp)
  obtain ⟨u,sum⟩ := exists_add_of_le ok
  rw [add_comm] at sum
  have wu : w ≤ u := le_of_add_le_add_right
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (100000:Time) ≤ 100002) zero_le) _).trans (stamp.trans sum.le))
  have elapsed : v ≤ u+10000000000*j.s.high := by
    apply endAt.trans
    rw [sum,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have paid : z+23*j.s.high ≤ w := by
    have pos := positive j
    have size := width j
    rw [mul_assoc] at after
    rify at pos size after ⊢;linarith only [pos,size,after]
  have clean := afterCoverage birth hit (paid.trans wu)
  have read : StockRead (g:=g) j o u v := by
    refine ⟨init,⟨fun lo₀ hi₀ => clean.paid lo₀ (hi₀.trans last),
      fun lo₀ hi₀ => clean.front lo₀ (hi₀.trans last)⟩,warm.trans wu,elapsed,?_,?_⟩
    · apply elapsed.trans
      rw [reachSpan]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show 10000000000 ≤ 10000000*j.s.Q by have := stockWidth j; omega)) zero_le) _
    intro y z range member
    obtain ⟨k,site,rfl⟩ := Cradle.Splice.spot member
    exact (postYoung P birth hit after (wu.trans range.1) (range.2.trans last)
      ((range.2.trans endAt).trans_lt bill) site member).trans_le (by have := Cradle.Glass.half j.s;omega)
  refine ageTrace read mem on (le_self_add.trans (sum.ge.trans first)) ?_
  intro x near r range cur
  have pos := positive j
  have past : w+j.s.high < r := by
    have h := range.1
    rify at stamp h sum pos ⊢;linarith only [stamp,h,sum,pos]
  have earlier : r+57031*j.s.high ≤ q := by
    have h := range.2
    rify at h sum pos ⊢;linarith only [h,sum,pos]
  have area := post birth hit (first.trans last) (P.late after) limit
  refine oldExcludes j area stock.1 stock.2 past cur (.inr ⟨earlier,?_⟩)
  have bound : |pitch j o i-pitch j o n| ≤ 64*(j.s.B:ℤ) := by
    rw [show pitch j o i-pitch j o n = ((i:ℤ)-n)*j.s.B from by
      unfold pitch Nineteen.place;ring,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ j.s.B)]
    exact mul_le_mul_of_nonneg_right close (by positivity)
  refine (abs_sub_le _ (pitch j o i) _).trans ((add_le_add near bound).trans ?_)
  rw [←add_mul]
  norm_num

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

