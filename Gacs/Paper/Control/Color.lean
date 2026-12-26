module

public import Gacs.Paper.Control.Output

/-! §21.4 consumes this at the §10.16 creator case, on the masked triple
used by the actual control update. No color assumption on the old
vacancy or on the payload decision. -/

@[expose] public section

namespace Gacs.Paper.Control

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen
open Ten (Input)
open scoped ENNReal
section
variable {s : Level} {i : Input (S s)} {d : D s}

/-- A sole visible source of a vacancy birth must really
issue the raw request and lend its own color. -/
theorem Follows.color (h : Follows i d) (blank : i.center.2.kind = .vac)
    (born : d.kind ≠ .vac) (l : Bool) (v : (i.side l).2.kind ≠ .vac)
    (other : i.side (!l) = vac s) :
    ((i.side l).2.req (!l)).on = true ∧ (i.side l).2.core.val.color = d.core.val.color := by
  have a : Fourteen.birth (requests i) := by
    by_contra g
    apply born
    rw [h.birth blank,birthKind,ite_eq_right g]
    exact blank
  have b : ((i.side l).2.req (!l)).on = true := by
    obtain r|⟨j,p⟩ := a.2
    · exact (v (r l)).elim
    by_cases e : j = l
    · subst j
      exact p
    have z : j = !l := by cases j <;> cases l <;> simp_all
    change ((i.side j).2.req (!j)).on = true at p
    rw [z,other] at p
    exact Bool.noConfusion p
  have c := h.activation (fun g => g.1 blank) born
  rw [change,ite_eq_left blank,birthEdit,ite_eq_left a] at c
  have t : d.core.val.color = birthColor i := congrArg (fun x => x.color) c
  refine ⟨b,?_⟩
  rw [t,birthColor]
  change _ = if ((i.side false).2.req true).on then (i.side false).2.core.val.color
      else if ((i.side true).2.req false).on then (i.side true).2.core.val.color
        else i.center.2.core.val.color
  cases l
  · exact (ite_eq_left b).symm
  · have g : ((i.side false).2.req true).on = false := by
      rw [show i.side false = _ from other]
      rfl
    rw [g,ite_eq_right Bool.false_ne_true]
    exact (ite_eq_left b).symm

end
end Gacs.Paper.Control
