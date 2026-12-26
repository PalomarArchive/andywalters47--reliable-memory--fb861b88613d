module

public import Gacs.Paper.Frontier.DuetStrandFinish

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

/-- Across the entire history the one capture mask buys ordinary calls
at the digit and its two immediate neighbours. -/
theorem cleanColumn (mid : Stage.inside j.s i Curtain.radius)
    (safe : j.cleanStrip o i Curtain.radius 0 t)
    (floor : 2*j.s.high ≤ v) (stop : w ≤ t) :
    Seventeen.Locus.Column j.A (pitch j o i) v w ∧
      ∀ u ∈ Set.Icc v w, viewed j.A (pitch j o i) u := by
  have clearAt (k : ℕ) (one : i-k+(k-i) ≤ 1) (y : Time) (range : y ∈ Set.Icc v w) :
      viewed j.A (pitch j o k) y := by
    intro u before seen
    change y < u+j.s.high at seen
    have late : j.s.high < u := lt_of_add_lt_add_right
      ((two_mul j.s.high).symm.le.trans_lt ((floor.trans range.1).trans_lt seen))
    have near : Stage.around i Curtain.radius k :=
      ⟨by have : 1 ≤ Curtain.radius := by decide
          omega,by have : 1 ≤ Curtain.radius := by decide
                   omega⟩
    have guard := safe k near u ⟨zero_le,before.trans (range.2.trans stop)⟩
    exact ⟨⟨fun _ small => (late.not_ge small).elim,fun _ => guard⟩,guard⟩
  have left : 0 < i := lt_of_le_of_lt (Nat.zero_le _) mid.1
  refine ⟨⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩,clearAt i (by omega)⟩
  · exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans floor
  · intro y range _
    exact clearAt i (by omega) y ⟨range.1.le,range.2⟩ y le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  · intro side y range
    cases side
    · cases i with
      | zero => omega
      | succ l =>
        rw [(j.pitch_next o l).2]
        exact clearAt _ (by omega) y range
    rw [(j.pitch_next o i).1]
    exact clearAt _ (by omega) y range

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

