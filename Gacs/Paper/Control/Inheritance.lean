module

public import Gacs.Paper.Control.Survivor

/-! G → E, §21.4. A real occupied update either keeps its color or takes it
from one adjacent port. This includes dormant activation and terminal calls. -/

@[expose] public section

namespace Gacs.Paper.Control
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped ENNReal

variable {s : Level} {i : Input (S s)} {d : D s}

private theorem Wake.inherits {e : Edit s} (w : Wake i e) (nonempty : e.kind ≠ .vac) :
    e.core.val.color = i.center.2.core.val.color ∨
    ∃ b, i.adjacent b = true ∧ e.core.val.color = (i.side b).2.core.val.color := by
  cases w with
  | start => exact .inl rfl
  | hold => exact .inl rfl
  | gone => exact (nonempty rfl).elim
  | member b _ adj _ => exact .inr ⟨b,adj,rfl⟩
  | expand b _ _ _ _ adj _ _ => exact .inr ⟨b,adj,rfl⟩

/-- The bit of an occupied successor has a physical source even when
its simultaneous payload write is arbitrary. -/
theorem Follows.inherits (f : Follows i d) (old : i.center.2.kind ≠ .vac)
    (new : d.kind ≠ .vac) :
    d.core.val.color = i.center.2.core.val.color ∨
    ∃ b, i.adjacent b = true ∧ d.core.val.color = (i.side b).2.core.val.color := by
  by_cases k : i.center.2.kind = .latent
  · have e : d.core.val.color = (change i).core.val.color := congrArg Head.color (f.head new)
    rw [e]
    exact (change_latent i f.clean k).inherits (f.kind ▸ new)
  exact .inl (f.live_hue ⟨old,k⟩ new)
end Gacs.Paper.Control
