module

public import Gacs.Paper.S17.Relight.SpreadRow
public import Gacs.Paper.Frontier.DuetImpactDeadline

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

/-- Every window beginning 23 upper dwells after the strike
has all the local tests used by the complete-row argument. -/
theorem afterCoverage (birth : j.startNear o t) (hit : hitAt j.s j.L j.h o 0 false y z)
    (after : z+23*j.s.high ≤ a) : Coverage (g:=g) j o a t := by
  constructor
  · intro u v au vt _ span
    exact post birth hit vt (le_trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
      (after.trans au)) span
  intro u v au vt floor _ i left
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans floor,?_⟩
  intro x near b order last
  have small : |x-pitch j o i| ≤ (j.s.B:ℤ) := by
    rcases near with rfl|⟨r,rfl⟩
    · change |pitch j o i - pitch j o i| ≤ _;simp
    change |Ten.shift (pitch j o i) r j.s.B - pitch j o i| ≤ _
    cases r <;> simp [Ten.shift]
  have relates : 25*|x-pitch j o i| ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left small (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by have := reach_modulus j.s;omega) (by positivity))
  have late : z+20*j.s.high ≤ b := by
    change u < b+3*j.s.high at order
    rify at after au order ⊢;linarith only [after,au,order]
  have area := post birth hit (last.trans vt) late le_self_add
  exact (area.check i left x relates).2 b ⟨le_rfl,le_rfl⟩ b le_rfl
    (lt_add_of_pos_right _ (j.M.P.pos.trans_le j.M.P.ordered))
end Impact


end FirstInk

end Duet
end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

