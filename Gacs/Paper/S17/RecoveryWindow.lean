module

public import Gacs.Paper.S17.PatchSite
public import Gacs.Paper.S17.ObservedBand

/-! §17.2 → §20.2. A common physical recovery window. Island and history tests need a guarded rectangle around a capture and enough margin for past observations. They do not need to see a second switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Gap15
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x : ℤ} {i m k : ℕ} {a b t v u w : Time}

structure RecoveryWindow (j : Stage p δ) where
  y : ℤ
  a : Time
  u : Time
  v : Time
  guarded : Twenty.guarded j.r j.h y a false
  early : ∀ t, u < t+6*j.s.high → a < t+2*j.s.next.high
  past : funded j.s → ∀ t, u < t+attribSpan j.s → a < t+2*j.s.next.high
  stop : v+3*j.s.high ≤ a+3*j.s.next.high
  after_start : captures j.r j.h y u → 2*j.s.high < u

namespace Closed
variable (e : j.Closed)

def window : j.RecoveryWindow where
  y := e.y
  a := e.a
  u := e.u
  v := e.v
  guarded := e.centered.1
  early t h := by
    have edge : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (look_margin _)
    have charge : 6*j.s.high ≤ 2*j.s.next.high := by
      calc
        _ ≤ (2*4)*j.s.high := mul_le_mul_of_nonneg_right (by norm_num) zero_le
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left edge zero_le
    exact (Twenty.first j.r j.h e.centered.2).1.trans_lt (h.trans_le (add_le_add_right charge _))
  past f t h := by
    have charge : attribSpan j.s ≤ 2*j.s.next.high :=
      (le_add_self.trans (history_paid f)).trans (by rw [two_mul]; exact le_self_add)
    exact (Twenty.first j.r j.h e.centered.2).1.trans_lt (h.trans_le (add_le_add_right charge _))
  stop := by
    have scale : 4*j.s.high ≤ j.s.next.high := le_add_self.trans (look_margin _)
    calc
      _ ≤ (e.a+2*j.s.next.high)+j.s.next.high := add_le_add e.centered.2.2.2.2
        ((mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 4) zero_le).trans scale)
      _ = _ := by ring
  after_start := e.after_start

end Closed

end Stage

end
end Gacs.Paper.Frontier
