module

public import Ports.Both
public import Ports.Current

/-! CLAUDE_1, 24 December 2026. §§10.4, 20.7. With the task's window padded by three bodies, the whole test region of
every colony which can be seen on either side is inside it, at any distance. So the premise of `good_samples` is there. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Thrust
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical Control
noncomputable section
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon
open Stage Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter
variable {g : Goal} {j : MachineStage g} {e : j.Task} {k : Bool} {o : ℤ} {c d s T v₀ : Time} {lo hi : ℕ → Time}

/-- **Every visible neighbour stands on an undamaged band, away from the strike.** -/
theorem calm_of (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀) : Calm e v₀ := by
  have pos : (0:Time) < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  intro k o d T side start stop off z reach t lo hi
  refine undamaged near hit ?_ ?_ (hi.trans (add_le_add_left stop _)) ?_
  · unfold Stage.reach at reach
    rw [Ten.in_I]
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at side ⊢ <;> omega
  · refine start.trans_lt (lo.trans ?_)
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) t
  rcases off with q|q
  · left
    rify at hi q pos ⊢
    linarith
  right
  rify at lo q pos ⊢
  linarith

theorem four_good (init : j.startBirth) (wide : Twenty.guarded j.r j.h e.x e.a true) (near : Gated.Near e)
    (hit : smudge j.s j.L j.h e.x e.a v₀) (cal : Calendar e lo hi) (first : e.u+1002*arc j.s ≤ lo 0)
    (start : s+20*j.s.high ≤ v₀ ∨ v₀+20*j.s.high ≤ e.u) (stop : v₀+20*j.s.high+1002*arc j.s ≤ s+c)
    (apart : ∀ r, r+1 < 16 → hi r+c < lo (r+1)) :
    ∃ p q r l, p < q ∧ q < r ∧ r < l ∧ l < 16 ∧ ∀ m ∈ [p,q,r,l], (∀ k, Good e k lo hi m) ∧
      (hi m < s ∨ s+c < lo m) ∧ ∀ x, around e x → ∀ t ∈ Set.Icc (lo m) (hi m), guard j.M j.h x t true :=
  good_samples init wide near hit (calm_of near hit) cal first start stop apart

end
end Gacs.Paper.Frontier.Cradle.Glass.Thrust
#print axioms Gacs.Paper.Frontier.Cradle.Glass.Thrust.four_good
