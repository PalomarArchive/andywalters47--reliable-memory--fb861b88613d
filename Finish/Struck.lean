module

public import Finish.Whole

/-! CLAUDE_1, 23 December 2026. §§19.2, 20.2. If the last candidate has no successor then a strike comes before
thirty dwells after it. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Parity.Height
open Stage Stage.Ballot Stage.Pending Shelter
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Caller.Field Live.Access Template
open Cradle.Glass
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task} {k : ℕ} {d t w z T : Time}
variable {init : j.startBirth} {run : GTargets.actual} {o : Bool}

theorem long_span (s : Level) (size : 100000000000 ≤ s.Q) : 56000001*s.high ≤ Gap15.attribSpan s := by
  refine le_trans ?_ (le_self_add : Gap15.destruction s ≤ _)
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  have one : 1 ≤ Gap15.armCost := by decide
  have two : 6*1*s.Q ≤ 6*Gap15.armCost*s.Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ one)
  exact_mod_cast (show 56000001 ≤ 6*Gap15.armCost*s.Q by omega)

/-- Damage read near a date of the period is a strike of its window. -/
theorem smudge_of (f : Gap15.funded j.s) (lo : e.u ≤ T) (hi : T ≤ e.v) (near : T < t+56000001*j.s.high)
    (tT : t ≤ T+3*j.s.high) (bad : Ten.affects j.L.L j.s.next.B j.h e.x t false) :
    smudge j.s j.L j.h e.x e.a t := by
  obtain ⟨y,side,hurt⟩ := bad
  refine ⟨y,side,⟨(completed e).window.past f t ((lo.trans_lt near).trans_le (add_le_add_right ?_ t)),
    (tT.trans (add_le_add_left hi _)).trans (completed e).window.stop⟩,hurt⟩
  exact long_span j.s (patch_size (size_ok g j))

/-- No strike from a dwell after e.u up to three dwells after T leaves the reserve at T, if T is far from e.u or a
strike comes later. -/
theorem Stand.reserved (S : Stand e init run o z) (zT : z ≤ T) (Tv : T ≤ e.v)
    (quiet : ∀ w, (completed e).window.impact w → T+3*j.s.high < w)
    (far : e.u+56000001*j.s.high ≤ T ∨ ∃ d, (completed e).window.impact d ∧ T+18*j.s.high ≤ d) :
    Nineteen.reserve j.s j.L j.h e.x T := by
  intro t near tT bad
  have hurt := smudge_of (Gap15.affordable (size_ok g j)) (S.start.trans zT) Tv near tT bad
  rcases far with far|⟨d,hit,late⟩
  · exact (quiet t ⟨lt_of_add_lt_add_right (far.trans_lt near),hurt⟩).not_ge tT
  have close := ((completed e).window.close_by hit hurt).1
  have up := (late.trans_lt close).trans_le (add_le_add_left tT _)
  rw [add_assoc,←add_mul] at up
  norm_num at up

/-- **A strike comes before thirty dwells after the last candidate.** -/
theorem Stand.struck (S : Stand e init run o z) : ∃ d, (completed e).window.impact d ∧ d < z+30*j.s.high := by
  by_contra! none
  have size : 100000000000 ≤ j.s.Q := (itinerary e run init).above.core.size
  have wide : 100000000000*j.s.high ≤ halfRead j.s := by
    rw [half_eq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le
  have more {x y : Time} (h : x ≤ y) : x*j.s.high ≤ y*j.s.high := mul_le_mul_of_nonneg_right h zero_le
  by_cases near : ∃ d, (completed e).window.impact d ∧ d ≤ z+halfRead j.s+3*j.s.high
  · obtain ⟨d,hit,_⟩ := near
    have zd := none d hit
    have two : z+2*j.s.high ≤ z+halfRead j.s := add_le_add_right ((more (by norm_num)).trans wide) _
    have quiet (w) (h : (completed e).window.impact w) : z+2*j.s.high+3*j.s.high < w := by
      refine lt_of_lt_of_le ?_ (none w h)
      rw [add_assoc,←add_mul]
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) (j.M.P.pos.trans_le j.M.P.ordered)) _
    refine S.absurd (S.rows two (fun ⟨w,h,l⟩ => (quiet w h).not_ge l) (S.start.trans le_self_add) le_rfl)
      (add_le_add_right (by simpa using more (show (1:Time) ≤ 2 by norm_num)) _) (S.inner two)
      (S.reserved le_self_add (S.inner two) quiet (.inr ⟨d,hit,?_⟩))
    refine le_trans ?_ zd
    rw [add_assoc,←add_mul]
    exact add_le_add_right (more (by norm_num)) _
  refine S.absurd (S.rows le_rfl near (S.start.trans le_self_add) le_rfl)
    (add_le_add_right (le_trans (by simpa using more (show (1:Time) ≤ 100000000000 by norm_num)) wide) _)
    (S.inner le_rfl) (S.reserved le_self_add (S.inner le_rfl) (fun w h => ?_) (.inl ?_))
  · by_contra! l
    exact near ⟨w,h,l⟩
  exact add_le_add S.start ((more (by norm_num)).trans wide)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Deposit
#print axioms Gacs.Paper.Frontier.WorkBand.Cycle.Deposit.Stand.struck
