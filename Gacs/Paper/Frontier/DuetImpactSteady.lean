module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactSettle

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

theorem steadySide (init : j.startBirth) (birth : j.startNear o t)
    (hit : hitAt j.s j.L j.h o 0 false y z)
    (P : Poll (g:=g) j o z p a w dye)
    (after : z+600*(j.s.Q:Time)*j.s.high ≤ w)
    (lo : p ≤ q) (hi : q ≤ p+600*(j.s.Q:Time)*j.s.high)
    (site : n < j.s.Q) (stock : stocked (g:=g) j o q n)
    (W : Extended (g:=g) j o (q+1) t)
    (early : q+1+6600000000*j.s.high ≤ v) (late : v ≤ q+1+3000000000000*j.s.high) :
    ∃ k < j.s.Q, 4*posAge j (pitch j o k) v + 8000000000048 ≤ j.s.Q := by
  obtain ⟨i,on,close,D,way⟩ := wingAt j o site
  let z := q+1+6600000000*j.s.high
  let y := pitch j o i
  have first : q+1 ≤ z := le_self_add
  have last := late.trans W.horizon
  have same (l) (e : l ∈ Set.Icc z v) : belonging j.A o y l :=
    (W.side ⟨e.1,e.2.trans late⟩ way).1
  have unit : 1 ≤ j.s.high := by
    unfold Level.high
    exact_mod_cast (show 1 ≤ Eleven.upper j.s.plan.R j.s.n from
      (scales_pos j.s.plan.large j.s.n).2.2)
  have ready : z ≤ q+9000000000*j.s.high := by
    unfold z
    rw [add_assoc]
    apply add_le_add_right
    refine (add_le_add_left unit _).trans ?_
    rw [←one_add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  have age := freshSide init birth hit P after lo hi stock (le_self_add.trans first)
    ready (early.trans last) on close (same z ⟨le_rfl,early⟩)
  have limit : v ≤ q+1+3014000000000*j.s.high := late.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have lane := W.throughout on first early limit
  have run := lane.run le_rfl early le_rfl (fun s h => (same s h).2)
  have drift := j.body_drift run (n:=3000000000000) (by
    rw [Nat.cast_ofNat]
    exact late.trans (add_le_add_left first _))
    (fun s h => W.young s ⟨first.trans h.1,h.2.trans limit⟩ _ (same s h))
  change posAge j (pitch j o i) v ≤ posAge j (pitch j o i) z + 2*3000000000000+2 at drift
  refine ⟨i,on,?_⟩
  have width := stockWidth j
  omega

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

