module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetSpineWindow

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

def toll : ℕ → ℕ
  | 0 => 100
  | m+1 => toll m + (3200500 + m*3200010 + 3200500)

theorem tollExact (s : Level) (a : Time) (n : ℕ) :
    charge s a n = a+(toll n:Time)*s.high := by
  induction n with
  | zero => simp [toll,charge]
  | succ n ih =>
    rw [charge,ih,toll,markTime]
    push_cast
    ring

/-- Even a completely full healing counter pays for the proof. -/
theorem paidBefore (s : Level) (a : Time) (d : n ≤ 44) :
    charge s a n ≤ a+3320000000*s.high := by
  have mono : Monotone toll := monotone_nat_of_le_succ (fun m => by rw [toll]; omega)
  rw [tollExact]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (mono d).trans (show toll 44 ≤ 3320000000 by decide)) zero_le) _

namespace Window
variable (W : Window (g:=g) j o a t)
include W

theorem tested (start : a ≤ u) (length : u ≤ v) (done : v ≤ t) :
    j.watchedRow o u v := by
  intro m site
  have floor := W.floor.trans start
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans floor,?_⟩
  intro y near z h l
  have test := W.dry.front (start.trans (le_max_left u z))
    (max_le (length.trans done) (l.trans done)) (floor.trans (le_max_left u z)) le_self_add m site
  exact test.test y near z (max_lt h (lt_add_of_pos_right z (mul_pos (by norm_num)
    (j.M.P.pos.trans_le j.M.P.ordered)))) (le_max_right _ _)

end Window

end Spine

end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

