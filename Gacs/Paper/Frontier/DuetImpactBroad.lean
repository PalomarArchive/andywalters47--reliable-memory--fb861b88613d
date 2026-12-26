module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactChooseWide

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

/-- A backwards path reaching as far as the damaged positions
must have crossed them before this strike. -/
theorem widePrice (j : MachineStage g)
    (far : ¬Stage.around i 999999999999999 n)
    (close : Stage.around i 500 m)
    (endAt : p ≤ z+100000000000000*j.s.high)
    (cone : arrives j.s m n v p) : v+20*j.s.high ≤ z := by
  let l := m-n+(n-m)
  have long : 900000000000000 ≤ l := by
    unfold Stage.around at far close
    unfold l;omega
  have paid : v+900000000000000*(j.s.low/4) ≤ p :=
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (show (900000000000000:Time) ≤ l by exact_mod_cast long) zero_le) _).trans cone
  have cap := (limits j.s).2.2.2.2
  have pos := positive j
  rify at paid pos endAt cap ⊢;linarith only [paid,endAt,cap,pos]

/-- In this entire time interval each local read is honest.
A replacement farther away is too recent to contribute. -/
theorem broadYoung (P : Poll (g:=g) j o z q a w dye)
    (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (inside : Stage.inside j.s i 1000000000000000)
    (clean : j.cleanStrip o i 1000000000000000 0 t)
    (near : Stage.around i 500 m) (start : w ≤ p) (last : p ≤ t)
    (endAt : p ≤ z+100000000000000*j.s.high)
    (soon : p < w+(j.s.compute:Time)*j.s.low)
    (member : belonging j.A o (pitch j o m) p) :
    posAge j (pitch j o m) p < j.s.compute := by
  let A := Ribbon.receiver305 g
  have floor : 2*j.s.high ≤ w := P.floor.trans (le_self_add.trans_eq P.warm)
  have watch : Cradle.Glass.Watch (a:=A) j o m w p := by
    refine ⟨floor,soon,?_,fun _ l => P.seed l⟩
    intro n site u early cone
    have done := cone.date.trans last
    have lo := floor.trans early.le
    by_cases covered : Stage.around i 999999999999999 n
    · have on : Stage.inside j.s n 1 := by
        unfold Stage.inside at inside ⊢;unfold Stage.around at covered;omega
      have area : j.cleanStrip o n 1 0 t := fun k lk =>
        clean k (by unfold Stage.around at covered lk ⊢;omega)
      exact (Ridge.localClean on area lo done).2 u ⟨le_rfl,le_rfl⟩
    exact (sideColumn birth hit lo done n site (.inl (widePrice j covered near endAt cone))).2
      u ⟨le_rfl,le_rfl⟩
  have on : m < j.s.Q := by unfold Stage.inside at inside;unfold Stage.around at near;omega
  have paid := regrants A j watch m on p start (by simp [Cradle.Glass.arrives]) member
  by_contra! violation
  exact (paid.trans_lt soon).not_ge
    (add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr violation) zero_le) _)
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

