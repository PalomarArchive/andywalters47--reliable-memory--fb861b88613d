module

public import Gacs.Paper.Gap15.ClockOriginStart

/-! G · §19.5 → §20.2. An acceptance outside the first paid window has a previous grid observation that already pays for the clock and decoder guards of its retained word. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m : ℕ} {i j : Event}


namespace Stage.Pending
variable {p : Design} {δ : ℝ} {j : Stage p δ} (e : j.Pending)


variable {w : Time}


theorem grid_cost (s : Level) :
    3*s.high+Nineteen.lookback s + 1 +62000000*s.high ≤ (bridgeLimit s:Time)*s.high := by
  have one : 1 ≤ s.high := by
    have pos := (scales_pos s.plan.large s.n).2.2
    unfold Level.high
    exact_mod_cast pos
  have eq : (Nineteen.lookback s:Time) = (2*s.Q:Time)*s.high := by
    unfold Nineteen.lookback Level.high;push_cast;rfl
  apply (add_le_add (add_le_add le_rfl one) le_rfl).trans
  rw [eq,←add_mul,show (3+2*↑s.Q)*s.high+s.high =
    (3+2*↑s.Q+1)*s.high by ring,←add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  have sz := (stages s).1
  exact_mod_cast (show 3+2*s.Q+1+62000000 ≤ bridgeLimit s by unfold bridgeLimit;omega)

theorem earlier_grid (g : candidate j.r j.h e.y w) (later : ¬e.roomAt w) :
    ∃ n : ℕ, (n:Time)+1 = w ∧ e.u+3*j.s.high+Nineteen.lookback j.s ≤ n := by
  have gap : e.u+3*j.s.high+Nineteen.lookback j.s+1 < w := by
    apply lt_of_add_lt_add_right (a:=62000000*j.s.high)
    simp only [add_assoc]
    refine lt_of_le_of_lt ?_ (lt_of_not_ge later)
    simpa only [add_assoc] using add_le_add_right (grid_cost j.s) e.u
  obtain ⟨n,eq⟩ := grid_candidate j.r j.h e.y j.gridline g
  cases n with
  | zero => exact False.elim (not_le_of_gt gap (by rw [eq,Nat.cast_zero]; exact zero_le))
  | succ n =>
    rw [Nat.cast_succ] at eq
    exact ⟨n,eq.symm,(lt_of_add_lt_add_right (gap.trans_eq eq)).le⟩

end Stage.Pending

end
end Gacs.Paper.Frontier
