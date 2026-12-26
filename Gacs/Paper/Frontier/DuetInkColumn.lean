module

public import Gacs.Paper.Frontier.DuetRetentionGoal

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1200000
variable {s : Level} {P : Tower} {n i k : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}
variable {g : Goal} {K : ℕ} {a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128)}
    {δ : ℝ} {j : Stage a.design δ}
variable {x o : ℤ} {q t : Time} {d : Bool}
open Splice
variable {b : Bool} {u v₀ w : Time} {r : ℕ}
open Ribbon RS
variable {l : Fin 3} {z : ℕ}
open Gap15 Seventeen.Locus
variable {h : Time}

variable {p₀ : ℕ}

/-- Only the endpoint observations of a complete print are needed. -/
structure Polled {p : Design} (j : Stage p δ) (o : ℤ) (w : Time) : Prop where
  clear : ∀ i < j.s.Q, viewed j.A (pitch j o i) w
  high : ∀ i < j.s.Q, Rain.base j.s + 8000*j.s.Q ≤ posAge j (pitch j o i) w



/-- The observed read pays the quarter-dwell of timing margin needed
to inspect both immediate neighbours even at its latest possible date. -/
theorem Watch.columnOf (watch : Watch (a:=a) j o i w h) (row : Polled j o w)
    (left : 0 < i) (right : i+1 < j.s.Q) (cost : q+j.s.low/4 ≤ h) :
    Column j.A (pitch j o i) w q := by
  have clearAt (k : ℕ) (ok : k < j.s.Q) (one : i-k+(k-i) ≤ 1)
      (y : Time) (range : y ∈ Set.Icc w q) : viewed j.A (pitch j o k) y := by
    rcases range.1.eq_or_lt with eq|after
    · exact eq ▸ row.clear k ok
    apply watch.clear k ok y after
    refine le_trans (add_le_add range.2 ?_) cost
    exact mul_le_of_le_one_left zero_le (by exact_mod_cast one)
  refine ⟨j.ground,rfl,rfl,rfl,?_,?_,?_⟩
  · exact (le_mul_of_one_le_left zero_le (by norm_num : (1:Time) ≤ 2)).trans watch.floor
  · intro y range _
    exact clearAt i (by omega) (by omega) y ⟨range.1.le,range.2⟩ y le_rfl
      (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
  · intro side y range
    cases side
    · cases i with
      | zero => omega
      | succ l =>
        rw [(j.pitch_next o l).2]
        exact clearAt _ (by omega) (by omega) y range
    rw [(j.pitch_next o i).1]
    exact clearAt _ right (by omega) y range

end
end Gacs.Paper.Frontier.Cradle.Glass

