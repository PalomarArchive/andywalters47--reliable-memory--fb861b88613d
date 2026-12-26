module

public import Gacs.Paper.Frontier.DuetContinuitySlices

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
open Fifteen Seventeen
namespace Ridge
variable {x X O Y : ℤ} {D : Bool} {p q : Time}

variable {τ : ℕ → Time}

theorem continuity : Continuity := by
  intro g j o i D a t p q τ _site terminal line
  have fund := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  let b := q+63960*j.s.high
  have dates : ∃ v, q ≤ v ∧ v ≤ t ∧ v ≤ b+4000000000*j.s.high ∧
      belonging j.A o (pitch j o i) v := by
    rcases le_total t (b+4000000000*j.s.high) with early|later
    · exact ⟨t,line.finish,le_rfl,early,terminal⟩
    obtain ⟨v,lo,hi,on⟩ := Slices.earlier line.slices (j.slice_bound fund) terminal le_rfl later
    exact ⟨v,le_self_add.trans lo.le,hi.trans later,hi,on⟩
  obtain ⟨v,qv,vt,clock,member⟩ := dates
  have limit : v ≤ p+11000000000*j.s.high := by
    apply clock.trans
    unfold b
    apply le_trans (add_le_add_left (add_le_add_left line.length _) _)
    rw [add_assoc,add_assoc,←add_mul,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine line.force (i:=0) (n:=43) (by decide) ((line.allDates _ (by decide)).2.trans qv)
    vt limit ?_ ?_
  · exact load_bound _ _
  simpa only [ray_zero] using member

#print axioms continuity

end Ridge

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

