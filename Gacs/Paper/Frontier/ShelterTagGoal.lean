module

public import Gacs.Paper.Frontier.ShelterSelect
public import Gacs.Paper.Frontier.WorkBandDoor

/-! §§19.3 and 20. The adjacency operands on either intact pass
are the majority of the three hardware latches at their reset dates.
No caller-supplied tag or external observation date is allowed. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
open Gacs.Paper.Uniform Live Live.Access Live.Desk Template
open Stage Stage.Ballot Stage.Pending Loading Loading.Adj
set_option maxRecDepth 3800
set_option maxHeartbeats 1600000
variable {g : Goal} {j : Stage (Assembly.receiver.design g) g.val} {e : j.Task}
    {r k : Fin 3} {i h : ℕ} {t v u : Time}

def physicalTags (e : j.Task) (run : GTargets.actual) (init : j.startBirth)
    (other : Bool) (notice : Bool → ℕ → Time) : Choice :=
  ⟨other,notice, fun _ i => (read e run init other).run.boot i⟩

def TagGoal : Prop :=
  ∀ (g : Goal) {j : Stage (Assembly.receiver.design g) g.val} (e : j.Task)
    (run : GTargets.actual) (init : j.startBirth) (other : Bool) (notice : Bool → ℕ → Time),
    let p := read e run init other
    let w := select e run init (physicalTags e run init other notice)
    ∀ i < j.s.Q, ∀ d, receivesAt j e.x p.a p.b i (alternative (skip e run init) other)
      d (pin g e w d)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
