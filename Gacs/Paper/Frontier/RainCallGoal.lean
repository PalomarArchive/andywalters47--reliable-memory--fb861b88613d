module

public import Gacs.Paper.Frontier.RainKeep

/-! §14.8 and §19.13. Connection between the installed order and every call used in the three encoding intervals and the final tally. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Ballot
open Eleven Twelve Thirteen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open scoped Classical
noncomputable section
set_option maxRecDepth 3600
set_option maxHeartbeats 1100000
variable {s : Level} {b : Bool} {i k t r n z : ℕ} {P : Tower}

variable {u : Fin 3}

def SignedCall : Prop :=
  ∀ (s : Level), 400000000 ≤ s.plan.R → ∀ i u t (x : Ten.Input View),
    slot s u i t x → t < 512*s.Q → ∀ aux cross adv,
    (issueWith Emergence.program s ⟨.guarded,305,aux⟩ x cross adv).mail.narrow =
      paint s u t x

def TallyCall : Prop :=
  ∀ (s : Level), 400000000 ≤ s.plan.R → ∀ x : Ten.Input View,
    x.center.head.member = false → x.center.head.live = true →
    Rain.verdict s ≤ Rain.clock s x.center.head.age → Rain.clock s x.center.head.age < Rain.base s + 1600*s.Q →
    ∀ aux cross adv,
    (issueWith Emergence.program s ⟨.guarded,305,aux⟩ x cross adv).mail.narrow =
      Rain.cast s x

end
end Gacs.Paper.Frontier.Cradle.Ballot

