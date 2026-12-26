module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineEnd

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


namespace Spine

variable {y : ℤ}

/-- At every date of the stated window, every site outside the central
399 pitches is present with the correct origin. No postulated recovery
of a single pitch, common observation, or copying action is needed. -/
theorem bothWings : BothWings := by
  intro g j o a t v W lo hi D m side cnt
  induction m with
  | zero => exact W.endHeld D lo hi
  | succ m ih =>
    have next := (sectorIndex cnt).mp side
    have k := Nat.lt_of_succ_lt cnt
    have prev : sector j.s o (pitch j o (edge j.s D m)) D := by
      apply (sectorIndex k).mpr
      cases D <;> simp only [ite_true,Bool.false_eq_true,ite_false] at next ⊢ <;> omega
    rw [←nextEdge cnt] at side ⊢
    have floor : a+3320000000*j.s.high ≤ v :=
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans lo
    exact (W.force prev side floor hi (ih prev k)).1

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

