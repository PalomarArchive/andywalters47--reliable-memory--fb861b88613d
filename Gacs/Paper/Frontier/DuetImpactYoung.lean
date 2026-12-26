module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactOrderGoal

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

theorem Poll.seed (P : Poll (g:=g) j o z q a w dye) (on : i < j.s.Q) :
    (j.data (pitch j o i) w).kind.live ∧ (j.data (pitch j o i) w).kind ≠ .member := by
  have past : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt P.warmAt
  have current := ((P.vote i on).1.1 w past le_rfl).1
  exact ⟨current.live,current.former⟩

theorem Poll.late (_P : Poll (g:=g) j o z q a w dye)
    (after : z+600*(j.s.Q:Time)*j.s.high ≤ w) : z+20*j.s.high ≤ w := by
  rw [mul_assoc] at after
  have pos := positive j
  have charge := width j
  rify at after pos charge ⊢;linarith only [after,pos,charge]

theorem postYoung (P : Poll (g:=g) j o z q a w dye)
    (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+600*(j.s.Q:Time)*j.s.high ≤ w)
    (start : w ≤ v) (last : v ≤ t) (soon : v < w+(j.s.compute:Time)*j.s.low)
    (on : i < j.s.Q) (mem : belonging j.A o (pitch j o i) v) :
    posAge j (pitch j o i) v < j.s.compute := by
  let A := Ribbon.receiver305 g
  have floor : 2*j.s.high ≤ w := P.floor.trans (le_self_add.trans_eq P.warm)
  have watch : Cradle.Glass.Watch (a:=A) j o i w v := by
    refine ⟨floor,soon,?_,fun _ l => P.seed l⟩
    intro l site u early cone
    exact viewAfter birth hit ((P.late after).trans early.le) (cone.date.trans last) site
  have paid := regrants A j watch i on v start (by simp [Cradle.Glass.arrives]) mem
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)

end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

