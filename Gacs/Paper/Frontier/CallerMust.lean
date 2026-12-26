module

public import Gacs.Paper.Frontier.CallerHeader

/-! §20.2. This obstruction needs only the raw upper control. In the
nonretiring non-Wipe case, every raw neighbourhood with the previous
centre control, and even every replacement decision, fails at an actual
control coordinate on entry to Process. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Caller
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template
open Strong (Word)
open scoped Classical Template.Eval
noncomputable section

variable {s : Level} {P : Tower} {n : ℕ} {p : Plan} {m : ℕ} {v : Literal p m}

open Live.Parity
open Live.Caller (outcome)
variable {g : Goal} {K : ℕ} (a : Assembly.Sized g K (Live.Recover.Receiver.literal 305 128))
    {δ : ℝ} (j : Stage a.design δ)
open Stage.Ballot (ageAt sourceAt)
open Fifteen
variable {x : ℤ} {u b t w z : Time}
open Stage Stage.Pending
set_option maxRecDepth 3600

theorem changes (q : Ten.Input (Control.S s)) (r : Control.Decision)
    (on : q.center.2.kind ≠ .vac) :
    Changed q.center.2 (Control.put (Control.step s q) r) := by
  unfold Changed
  rw [Control.put_kind,Control.put_tick]
  exact ⟨fun e => (Control.licensed _ on e).2.1,fun l => Control.toggle _ l⟩

variable (e : j.Pending) (d : e.Successive w z t)
    (f : Gap15.funded j.s) (room : Lift21.wideEnough ≤ j.s.plan.R)
    (dry : j.clearBand e.y (leadIn j.s w) t) (stop : t ≤ e.v)

def contradictionAt (w b : Time) :=
  ∀ (q : Ten.Input (Control.S j.s.next)), q.center.2 = (e.readAt w).2.1 →
    ∀ r : Control.Decision, ∃ i : Fin (Binary.width j.s.next),
      Field.captured a j e.y (seedAt j.s w) b i.val ≠ Binary.code (Control.put (Control.step j.s.next q) r) i

include d f room dry stop

end
end Gacs.Paper.Frontier.Caller

