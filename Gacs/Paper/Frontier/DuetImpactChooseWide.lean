module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactShoulders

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

/-- The same symbol intervals work at every switch of the
first capture. Only the estimate on the available space changes. -/
theorem chooseWide (birth : j.startCapture o t) : ∃ mask, Wide (g:=g) j o t mask := by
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
  obtain ⟨m,edge,dry⟩ := Curtain.largeShoulders book A.scale A.margins.smallGap A.width
    (Stage.patch_size (room_of_width j.s A.margins.smallGap))
  have own (f : Scalar.Symbols j.s) (away : Twenty.outside m f.val)
      (k : Scalar.Bits j.s (Ribbon.receiver305 g).degree) :=
    dry f.val away f.isLt k.val (k.isLt.trans_eq (Height.width j.s A.scale))
  refine ⟨m,⟨edge,?_⟩,own⟩
  intro f away k
  let i := Caller.offset j.s f k
  have h : Stage.inside j.s i 1000000000000000 := (own f away k).1
  have clean : j.cleanStrip o i 1000000000000000 0 t := (own f away k).2
  have r : Curtain.radius = 1000000063 := rfl
  change Stage.inside j.s i Curtain.radius ∧ j.cleanStrip o i Curtain.radius 0 t
  constructor
  · unfold Stage.inside at h ⊢;omega
  intro n near
  exact clean n (by unfold Stage.around at near ⊢;omega)
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

