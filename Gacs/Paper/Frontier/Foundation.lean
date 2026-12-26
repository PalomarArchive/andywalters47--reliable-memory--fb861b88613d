module

public import Gacs.Paper.Frontier.Queries
public import Gacs.Paper.Uniform.LiveAttach
public import Gacs.Paper.Uniform.Choice

/-! §§11 and 19. The tower, its executable literal program, margins and
three reader identities. Assembly.parity supplies every field simultaneously. -/

@[expose] public section

namespace Gacs.Paper
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fifteen Nineteen Twenty Frontier
open scoped Classical ENNReal
noncomputable section

/-- A specified scalar program and its actual frame. The
physical tests below refer to these exact space and time prices. -/
def Uniform.Fabric.staged (v : Uniform.Template.Writer) (A : ℕ) (p : Design) (n : ℕ)
    (e : Uniform.Fabric.affordable A (p.lev n) (p.slots n).utility)
    (f : Eleven.funded p.plan)
    (r : Uniform.Fabric.threshold (v.rules Uniform.Template.calls) A p.plan.h ≤ p.plan.R) :=
  p.frame n (Uniform.Fabric.allowance v A p n)
    (Uniform.Fabric.room v A p n e f r) (Uniform.Fabric.clock v A p n e f r)

namespace Frontier.Design

/-- The physical and interpreted machines share the mail
count and the same local work and codec prescriptions. A
literal program needs to implement those exact formulas. -/
abbrev Instructions (p : Design) :=
  Uniform.Live.Access.Literal p.jobs (p.plan.h-1)

def coefficient (p : Design) :=
  Uniform.Live.Store.coefficient Physical.fixed p.plan.h

theorem affordable (p : Design) (n : ℕ) :
    Uniform.Fabric.affordable p.coefficient (p.lev n) (p.slots n).utility :=
  Uniform.Live.Store.affordable (p.lev n) Physical.fixed

theorem directory (p : Design) (n : ℕ) :
    p.args n = Uniform.Template.settings (p.lev n) (p.slots n) := rfl

end Frontier.Design

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
structure Installation where

  -- The fixed tower and the margins in §21.
  design : Goal → Design
  resources : ∀ g, Eleven.funded (design g).plan
  large : ∀ g, 2*SelfOrg.cost ≤ (design g).plan.R
  enough : ∀ g, Lift21.speed * SelfOrg.rate g.val (design g).plan ≤ ((design g).plan.a:ℝ)^2
  room : ∀ g, Lift21.wideEnough ≤ (design g).plan.R

  -- The scalar writer must realize the same physical switch.
  -- The directory and register width are fixed functions of the level.
  instructions : ∀ g, (design g).Instructions
  fixed : ∀ g, (design g).program = (Uniform.Live.Desk.machine (instructions g)).source
    Uniform.Template.calls (Uniform.Fabric.multiplier (design g).coefficient (design g).plan.h)
  funds : ∀ g, Uniform.Fabric.threshold ((Uniform.Live.Desk.machine (instructions g)).rules Uniform.Template.calls)
    (design g).coefficient (design g).plan.h ≤ (design g).plan.R
  stores : ∀ g n, ∀ b t, ((design g).wire n).random (((design g).wire n).store b t) = b
  random : ∀ g n, ∀ t v, ((design g).floor (n+1)).L.rand (((design g).reader n).tracks.pack t v) =
      ((design g).wire n).random t
  hue : ∀ g n, ∀ t v, (((design g).floor (n+1)).display (((design g).reader n).tracks.pack t v)).color 0 =
      ((design g).wire n).hue t

end
end Gacs.Paper
