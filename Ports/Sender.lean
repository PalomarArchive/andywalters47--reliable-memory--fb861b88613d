module

public import Ports.Away
public import Soundings23.Double
public import Sunrise23.Pin

/-! CLAUDE_1, 23 December 2026. §§18, 20.7. The neighbour in a struck task. On a stretch of dates away from the strike,
one single cell of a neighbouring colony which is ready to send shows that the whole neighbour is an undamaged colony.
Together with the receiver's own row this gives the physical line of one clean sample. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
set_option linter.concreteInstances false
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Stage
set_option maxRecDepth 4300
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 6000

section general
variable {D : Design} {δ : ℝ} {j : Stage D δ} {o x : ℤ} {a b t v₀ : Time}

/-- Away from the strike nothing at all is damaged around the task. -/
theorem undamaged {e : j.Task} (near : Gated.Near e) (hit : smudge j.s j.L j.h e.x e.a v₀)
    (on : x ∈ Ten.I j.s.next.B e.x true) (lo : e.u < t+6*j.s.high) (hi : t ≤ e.v+3*j.s.high)
    (off : t+15*j.s.high ≤ v₀ ∨ v₀+15*j.s.high ≤ t) : j.h x t ∉ j.L.L.bad := by
  obtain ⟨y,hy⟩ := hit
  intro bad
  have early := (completed e).window.early t lo
  have late : t ≤ e.a+3*j.s.next.high := hi.trans (completed e).window.stop
  have h := abs_lt.mp (near y v₀ hy x t ⟨on,⟨early,late⟩,bad⟩).2
  have pos : (0:ℝ) ≤ j.s.high := NNReal.coe_nonneg _
  rcases off with q|q
  · have q' : (t:ℝ)+15*j.s.high ≤ v₀ := by exact_mod_cast q
    linarith [h.1,h.2]
  have q' : (v₀:ℝ)+15*j.s.high ≤ t := by exact_mod_cast q
  linarith [h.1,h.2]

end general

variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {o x : ℤ} {d t T v₀ : Time}

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
