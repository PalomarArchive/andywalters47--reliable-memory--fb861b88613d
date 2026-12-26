module

public import Gacs.Paper.Time19.FirstAt
public import Gacs.Paper.Frontier.Young
public import Gacs.Paper.Frontier.Opening
public import Gacs.Paper.Frontier.Queries
public import Gacs.Paper.Lift21.Contact

/-! §21.5. From an arbitrary observed contact advance one body within
the original 25 upper dwells. The machine starts on its own path.
The early vacant-to-latent births must also load the printed countdown. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

def Stage.startQuick {p : Design} {d : ℝ} (j : Stage p d) :=
  ∀ x t, t ≤ j.M.P.upper → guard j.M j.h x t true →
    Ten.birth j.M.L j.h x t → ∀ i, cooldown j.issuer (j.h x t) i = creatingDelay

def ReachGoal : Prop :=
  ∀ {p : Design} {d : ℝ} (r : Rise p d),
    let j : Stage p d := ⟨r.m,r.n+1,r.w,r.localInput.init,r.localInput.next⟩
    j.startBirth → j.startQuick → replenish (shown p.orbit) r.w (r.n+1) →
      Lift21.oneBody p.orbit r.w r.n r.x

end
end Gacs.Paper.Frontier
