module

public import Gacs.Paper.Frontier.DuetFirstCoverGoal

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

/-- The first commitment supplies its own test rectangle. Put its left
edge at zero so that the mask is valid throughout the colour ballots,
including on a history damaged before capture. -/
theorem firstCover : FirstCover := by
  intro g j o t birth
  let A := Ribbon.receiver305 g
  have high : 0 < j.s.next.high := (limits j.s.next).2.2.1.trans_le (limits j.s.next).2.2.2.1
  have early (v : Time) : 0 < v+2*j.s.next.high := by positivity
  have wide : Twenty.guarded j.r j.h o 0 true :=
    birth.2.1 0 zero_le (birth.1.trans (by rw [zero_add,two_mul];exact le_self_add))
  have win : t+3*j.s.high ≤ 0+3*j.s.next.high := by
    have scale : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (Stage.Closed.look_margin _)
    have small : 3*j.s.high ≤ j.s.next.high :=
      (mul_le_mul_of_nonneg_right (show (3:Time) ≤ 4 by norm_num) zero_le).trans scale
    calc
      _ ≤ j.s.next.high + j.s.next.high := add_le_add birth.1 small
      _ = 2*j.s.next.high := (two_mul _).symm
      _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (show (2:Time) ≤ 3 by norm_num) zero_le)
        le_add_self
  let book : j.RecoveryWindow := {
    y := o
    a := 0
    u := 0
    v := t
    guarded := Twenty.direct j.r j.h wide
    early := fun r _ => early r
    past := fun _ r _ => early r
    stop := win
    after_start := by
      intro stamp
      have row := (stamp.2.1 0 le_rfl le_self_add).1
      let i := Nineteen.place j.s o 0
      have on := row.2.2 0 (show 0 < j.s.Q from lt_of_lt_of_le (by decide) (stages j.s).1)
      have active : j.present i 0 := on.1
      have old := Stage.dormant_zero active
      have m : (j.data i 0).kind = .member := on.2
      exact Kind.noConfusion (old.1.symm.trans m) }
  obtain ⟨m,edge,dry⟩ := Curtain.spaceWithEdge book A.scale A.margins.smallGap A.width
    (Stage.patch_size (room_of_width j.s A.margins.smallGap))
  refine ⟨m,edge,?_⟩
  intro f away k
  exact dry f.val away f.isLt k.val (k.isLt.trans_eq (Height.width j.s A.scale))

theorem firstDelivered : FirstDelivered := by
  intro g j o t m d clear done
  obtain ⟨u,w,physical,row,ink,vote,ow,short,protected₀⟩ := done
  rw [←ink]
  intro f away k i
  let A := Ribbon.receiver305 g
  obtain ⟨watch,safe⟩ := protected₀ f away k
  have inside : Stage.inside j.s i Curtain.radius := (clear.2 f away k).1
  have left₀ : 0 < i := lt_of_le_of_lt (Nat.zero_le _) inside.1
  have right₀ : i+1 < j.s.Q := lt_of_le_of_lt (Nat.succ_le_succ (Nat.le_add_right _ _)) inside.2
  exact (Cradle.Glass.retention A j row (i:=i) left₀ right₀ ow short watch safe
    (Scalar.rail j.s f)).trans (Cradle.Glass.dated A j row vote f k)
#print axioms firstCover
#print axioms firstDelivered

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

