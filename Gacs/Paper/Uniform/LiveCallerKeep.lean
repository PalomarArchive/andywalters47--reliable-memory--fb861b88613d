module

public import Gacs.Paper.Uniform.LiveCallerCut

/-! §19.12. A local specification of idle and terminal calls using only two recorded controls and four stored coordinates. All source tests refer to the old physical register, even on a call changing age. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Caller
open Twelve Thirteen Seventeen Template Systematic
open scoped Classical Template.Eval Control
noncomputable section
variable {s : Level} {p : Access.Plan} {i : Ten.Input View}


structure Rails (s : Level) (a b : Control.D s) (old new : Thread) : Prop where
  idle : a.kind = .member → Rest.idleAge s a.core.val.age.val →
    (a.core.val.age.val ≠ s.U-1 ∨ b.core.val.age.val ≠ 0) →
    ∀ j, new (Slot.box Slot.util j) = old (Slot.box Slot.util j) ∧
      new (Slot.box Slot.hold j) = old (Slot.box Slot.hold j)
  reset : a.kind = .member → b.kind = .member → a.core.val.frozen.val = 0 →
    a.core.val.age.val = s.U-1 → b.core.val.age.val = 0 →
    ∀ j, new (Slot.box Slot.util j) = old (Slot.box Slot.hold j)

variable {k : ℕ} (cfg : Live.Config) (run : Need → Rows) (i : Ten.Input (Live.Cell s k))

theorem reply :
    let raw := ports i Live.Cell.raw
    let z := Control.step s raw
    let march := decide (z.kind ≠ .vac ∧ z.core.val.age.val ≠ raw.center.2.core.val.age.val)
    let same := decide (z.kind ≠ .vac ∧ z.core.val.addr.val = raw.center.2.core.val.addr.val)
    (switchWith run cfg i).effect =
      issueWith run s cfg (looks i) (copiedNow s i) march same := rfl

theorem writes (mode : cfg.mode = .guarded) (fee : calendarFee cfg.setup ≤ s.plan.R) {new : Thread}
    (back : ∀ j < Ribbon.count, new j = (switchWith run cfg i).effect.mail.narrow j) :
    Rails s i.center.raw.2 (switchWith run cfg i).control i.center.scalar.narrow new := by
  constructor
  · intro live l early j
    have h := no cfg run i early
    have m : (looks i).center.head.member = true := decide_eq_true live
    rw [back _ (by cases j <;> decide),back _ (by cases j <;> decide),reply,h]
    exact before cfg run mode m l fee _ j
  intro live stay cold last zero j
  have h := yes cfg run i live stay cold last zero
  have m : (looks i).center.head.member = true := decide_eq_true live
  have l : Rest.idleAge s i.center.raw.2.core.val.age.val :=
    Or.inr (by have := stages s;omega)
  rw [back _ (by cases j <;> decide),reply,h]
  exact transfer cfg run mode m l fee _ j


end
end Gacs.Paper.Uniform.Live.Caller

