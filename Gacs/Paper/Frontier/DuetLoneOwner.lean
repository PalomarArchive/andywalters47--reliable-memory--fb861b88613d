module

public import Gacs.Paper.Frontier.DuetFullArc
public import Gacs.Paper.Frontier.DuetOwnerLag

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

theorem loneOwner : LoneOwner := by
  intro g j e y t init arc early endAt owner
  have funds := Gap15.affordable (room_of_width j.s (Assembly.receiver.room g))
  let D := (atCell j.A ⟨y,t⟩).color
  obtain ⟨x,b,bt,first⟩ := Cradle.Splice.first j
    (show Owned j e.x y t D from ⟨owner,rfl⟩)
  have dry (v : Time) (bound : v ≤ b) :=
    arc v ((add_le_add_left (bound.trans bt) _).trans endAt) (early.trans le_add_self)
  have past : 1200*(j.s.Q:Time)*j.s.high < b := by
    obtain ⟨i,on,atP⟩ := Cradle.Splice.spot first.1.1
    have seen : deepPast j.s j.L j.h x b := by
      rw [atP]
      exact dry b le_rfl i on
    exact ownerLag (y:=e.x) init seen first.1.1.2 (fun _ _ => first.1.1)
  obtain ⟨v,w,win⟩ := Cradle.Glass.dates j.s past
  let z := b-500*(j.s.Q:Time)*j.s.high
  have low : v+j.s.high < w :=
    lt_of_le_of_lt (add_le_add_right (le_mul_of_one_le_left zero_le
      (by norm_num : (1:Time) ≤ 267)) _) win.back
  have earlier : z < b := by
    have pos : 0 < j.s.high := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
    have q : 0 < (j.s.Q : Time) :=
      Nat.cast_pos.mpr (by have := (stages j.s).1;omega)
    exact (lt_add_of_pos_right z (by positivity : 0 < 500*(j.s.Q:Time)*j.s.high)).trans_eq win.end₀
  have wz : w ≤ z := le_self_add.trans win.fee.le
  have area : Cradle.Splice.Survey j e.x v b :=
    fun i on => ⟨dry b le_rfl i on,win.floor,win.scope⟩
  have area' : Cradle.Splice.Survey j e.x v z :=
    fun i on => ⟨dry z earlier.le i on,win.floor,earlier.le.trans win.scope⟩
  obtain ⟨base,old,_⟩ := Cradle.Splice.ancestor j funds area first (low.trans_le wz)
    earlier win.price
  have stamp := Cradle.Splice.dated j funds area' base old win.back win.fee
  have endW := (add_le_add_left ((wz.trans earlier.le).trans bt) (3*j.s.high)).trans endAt
  exact ⟨w,_,win.berth.le.trans bt,datedBallot e init arc low endW stamp
    (fun _ _ _ => early.trans le_add_self)⟩

#print axioms loneOwner

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

