module

public import Gacs.Paper.S17.ReserveIncident

/-! §17.2 → §20.2. A failed lower member test on or just after a warm prefix supplies an actual hit after the capture, with both time margins retained. It does not assume that the first breakdown coincides with the strike. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Gap15
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}

namespace RecoveryWindow
variable (e : j.RecoveryWindow)

/-- A failed test exhibits a paid mark, not only a coordinate of a
possible disruption. Record both margins for the restoration bound. -/
theorem failure (first : captures j.r j.h e.y e.u) (lo : e.u ≤ b)
    (span : u ≤ b+36*j.s.high) (room : b+62000000*j.s.high ≤ e.v)
    (on : k < j.s.Q) (back : b ≤ t+2*j.s.high) (stop : t ≤ u+3*j.s.high)
    (bad : ¬guard j.M j.h (Nineteen.place j.s e.y k) t true) :
    ∃ r, e.impact r ∧ b < r+6*j.s.high ∧ r ≤ b+42*j.s.high := by
  have bound : t ≤ b+39*j.s.high := by
    apply stop.trans
    apply (add_le_add_left span _).trans
    rw [add_assoc,←add_mul,show (36:Time)+3=39 by norm_num]
  have date : t ≤ e.v := bound.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans room)
  by_contra no
  apply bad
  refine e.pitch_test on (lo.trans back) date ?_
  intro z r hit _ delay later
  apply no
  refine ⟨r,e.recent_hit first (lo.trans back) delay ⟨z,hit⟩,?_,?_⟩
  · exact back.trans_lt ((add_lt_add_left delay (2*j.s.high)).trans_eq (by ring))
  exact later.trans ((add_le_add_left bound (3*j.s.high)).trans_eq (by ring))

theorem available (r : Time) (near : r ≤ b+42*j.s.high) :
    r+60000000*j.s.high < b+62000000*j.s.high := by
  apply lt_of_le_of_lt (add_le_add_left near _)
  rw [add_assoc,← add_mul]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
    (j.M.P.pos.trans_le j.M.P.ordered)) _

end RecoveryWindow

end Stage

end
end Gacs.Paper.Frontier
