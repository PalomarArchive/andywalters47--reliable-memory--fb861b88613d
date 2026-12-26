module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetPassageHeld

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

namespace Passage
open Seventeen.Locus

/-- Move one pitch inward before the center. -/
theorem aimed.next (h : aimed j.s o x D (n+1)) : aimed j.s o (near j.A x D) D n := by
  obtain ⟨k,eq,on,side⟩ := h
  refine ⟨k+sign D,by rw [offsetPitch,eq,add_mul,add_assoc],?_⟩
  cases D <;> simp [sign,Twelve.center,innerAddr] at side on ⊢ <;> omega

theorem aimed.laneAt (h : aimed j.s o x D n) (W : Window (g:=g) j o a t)
    (au : a ≤ u) (uv : u ≤ v) (stop : v ≤ a+14000000000*j.s.high) :
    Lane (g:=g) j o x u v := by
  obtain ⟨k,eq,on,_⟩ := h
  have pos : k.toNat < j.s.Q := by unfold innerAddr at on;omega
  have place : x = pitch j o k.toNat := by
    simp only [pitch,Nineteen.place,Int.toNat_of_nonneg on.1]
    exact eq
  rw [place]
  exact lane W pos au uv stop

/-- The interior support of a one-way neighbor propagates one
pitch outward per marking interval, even after repeated losses. -/
theorem along : Along := by
  intro g j o a t u v i D W hi far start space stop
  let x := pitch j o i
  have aim : aimed j.s o x D (21+1) := ⟨i,rfl,by unfold innerAddr;omega,far⟩
  have end' : v ≤ a+14000000000*j.s.high :=
    stop.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have av : a ≤ v := le_self_add.trans (start.trans (le_self_add.trans space))
  intro x' sh on
  exact heldBy (lane W hi le_rfl av end') (aim.next.laneAt W le_rfl av end')
    start space le_rfl aim (by decide)
    (fun c date _ restore => restore v ⟨date.2,le_rfl⟩ sh) on

end Passage

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

