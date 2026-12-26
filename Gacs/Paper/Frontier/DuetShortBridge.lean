module

public import Gacs.Paper.Frontier.DuetSurface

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

variable {y : ℤ}
/-- A clean vertical bridge is available within sixty positions,
including when the strike touches either end of the row. -/
theorem shortBridge (j : MachineStage g) (o y : ℤ) (k : ℕ) (on : k < j.s.Q) :
    ∃ i < j.s.Q, 30*(j.s.B:ℤ) ≤ |y-pitch j o i| ∧ i ≤ k+60 ∧ k ≤ i+60 := by
  by_cases far : 30*(j.s.B:ℤ) ≤ |y-pitch j o k|
  · exact ⟨k,on,far,by omega,by omega⟩
  have sz := (stages j.s).1
  have close := abs_lt.mp (not_le.mp far)
  unfold Cradle.Splice.pitch Nineteen.place at close
  by_cases room : k+60 < j.s.Q
  · refine ⟨k+60,room,?_,le_rfl,by omega⟩
    unfold Cradle.Splice.pitch Nineteen.place
    push_cast
    refine le_trans ?_ (neg_le_abs _)
    linarith only [close.2]
  have low : 60 ≤ k := by omega
  refine ⟨k-60,by omega,?_,by omega,by omega⟩
  unfold Cradle.Splice.pitch Nineteen.place
  rw [Nat.cast_sub low]
  push_cast
  refine le_trans ?_ (le_abs_self _)
  linarith only [close.1]

theorem postHigh (voted : Cradle.Splice.Voted j o a w dye) (after : a+j.s.high < w)
    (i : ℕ) (site : i < j.s.Q) :
    Mature (atCell j.A ⟨pitch j o i,w⟩) (2496*j.s.Q) ∧
    Twelve.colony (pitch j o i) (atCell j.A ⟨pitch j o i,w⟩).toHead = o ∧
    (atCell j.A ⟨pitch j o i,w⟩).color = dye := by
  obtain ⟨⟨paid,tint⟩,high⟩ := voted i site
  obtain ⟨m,own,_⟩ := paid w after le_rfl
  refine ⟨⟨m.live,m.former,?_⟩,own,tint w after le_rfl⟩
  change j.s.U-1 ≤ posAge j (pitch j o i) w + _
  unfold Rain.base at high
  omega

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

