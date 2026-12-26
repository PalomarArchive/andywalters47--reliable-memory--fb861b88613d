module

public import Gacs.Paper.Frontier.DuetSeatShift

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

theorem orderedArm (survey : Survey j o a w) (warm : a+267*j.s.high < w)
    (vote : Cradle.Splice.Voted j o a w dye)
    (on : i < j.s.Q) (growth : (heldFace (g:=g) j o w i).kind = .growth D) :
    FaceRun (g:=g) j o w D := by
  let c := heldFace (g:=g) j o w
  have face (k : ℕ) (ok : k+1 < j.s.Q) := stampedEdge survey warm vote ok
  have grid : Twelve.addressed (fun k => (c k).toHead) j.s.Q := fun _ ok => (face _ ok).1
  have enough := (stages j.s).1
  have hi : a+j.s.high < w := (add_le_add_right
    (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 267)) _).trans_lt warm
  have legal (k) : Twelve.legal (c k).toHead := (j.data (pitch j o k) w).core.property
  have fixed : (c i).addr.val = (i:ℤ)+sign D*j.s.Q :=
    seatShift ((vote i on).1.1 w hi le_rfl).2.1 (legal i) growth
  have seats (k) (ok : k < j.s.Q) : (c k).addr.val = (k:ℤ)+sign D*j.s.Q := by
    have first : (c i).addr.val = (c 0).addr.val+i := Twelve.offset grid on
    have next : (c k).addr.val = (c 0).addr.val+k := Twelve.offset grid ok
    omega
  have same (k) (ok : k < j.s.Q) : (c 0).kind = .germ ↔ (c k).kind = .germ := by
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (by omega)).trans (face _ ok).2.1
  have kinds (k) (ok : k < j.s.Q) :=
    wingKind (X:=c k) ok (legal k) ((vote k ok).1.1 w hi le_rfl).1.live
      ((vote k ok).1.1 w hi le_rfl).1.former
      (fun h => Kind.noConfusion (growth.symm.trans ((same i on).mp ((same k ok).mpr h))))
      (seats k ok)
  refine ⟨fun k ok => ⟨seats k ok,(kinds k ok).1⟩,?_,fun k ok => (face _ ok).2.2⟩
  let l := (Twelve.endAddr j.s D).toNat
  have last : l < j.s.Q ∧ Twelve.endAddr j.s D = l := by
    unfold l Twelve.endAddr;cases D <;> simp <;> omega
  exact ⟨l,last.1,last.2,(kinds l last.1).2 last.2⟩

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

