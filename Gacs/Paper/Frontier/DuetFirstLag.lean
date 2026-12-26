module

public import Gacs.Paper.Frontier.DuetRemote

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

theorem firstLag (init : j.startBirth) (birth : j.startNear o t)
    (cap : captures j.r j.h o t) : reachSpan j.s < t := by
  obtain ⟨i,site,clear⟩ := remote birth
  have funds := Gap15.affordable (s:=j.s) (room_of_width j.s (Assembly.receiver.room g))
  have row := (cap.2.1 t le_rfl le_self_add).1.cohort
  exact captureLag (y:=o) init clear (row.2 i site).2
    (fun low high => j.at_stamp funds site row clear le_rfl low high)

theorem lateDry (birth : j.startNear o t)
    (late : ∀ y z, hitAt j.s j.L j.h o 0 false y z →
      t ≤ z+1200*(j.s.Q:Time)*j.s.high)
    (paid : b+1300*(j.s.Q:Time)*j.s.high ≤ t) (k : ℕ) (site : k < j.s.Q) :
    deepPast j.s j.L j.h (Nineteen.place j.s o k) b := by
  intro x near z time _ hurt
  have h := late x z (birthSide birth (le_self_add.trans paid) site near time hurt)
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have units : j.s.high ≤ (j.s.Q:Time)*j.s.high :=
    le_mul_of_one_le_left zero_le (by exact_mod_cast
      (show 1 ≤ j.s.Q by have := (stages j.s).1;omega))
  rw [mul_assoc] at h paid
  rify at pos units h paid time
  linarith only [pos,units,h,paid,time]

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

