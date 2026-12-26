module

public import Gacs.Paper.Frontier.CradleSkew
public import Gacs.Paper.Frontier.RainGoal

/-! §19.13. Either an earlier member really existed, or every lower writer has already passed the three ballot ranges at the same observation. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open SelfOrg Nineteen Uniform.Live
variable {p : Design} {δ : ℝ}

/-- One common time after the vote on every pitch. This is only the
upper endpoint of the run. The calls leading to it still matter. -/
def Voted (r : Stage p δ) (o : ℤ) (a u : Time) (d : Bool) :=
  ∀ k < r.s.Q, let y := pitch r o k
    Dye r.A y o a u d ∧ Rain.base r.s + 8000*r.s.Q ≤ posAge r y u

def DatedGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o x : ℤ} {a u t : Time},
    funded r.s → Survey r o a t →
    Twelve.colony x (atCell r.A ⟨x,t⟩).toHead = o →
    Mature (atCell r.A ⟨x,t⟩) (768*r.s.Q) →
    a+267*r.s.high < u → u+oldLag r.s r.s.Q = t →
    Voted r o a u (atCell r.A ⟨x,t⟩).color

/-- This statement uses the physical lower cohort and the genuine
local input. A previously hidden member period is a distinct case. -/
def ResolveGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (R : Rise p δ) {o : ℤ} {a u v t b : Time},
    let r := lower R
    funded r.s → |o-R.x| ≤ 198*Lift21.big p.plan R.n → b ≤ start p.plan (R.n+1) →
    2*r.s.high ≤ a → a+267*r.s.high < u → u+oldLag r.s r.s.Q = t →
    v+r.s.high < t → a ≤ v → t ≤ b → b ≤ a+reachSpan r.s →
    b+r.s.high ≤ t+(512*r.s.Q:Time)*r.s.high → cohort r.r r.h o b →
    (∃ y w, w ∈ Set.Icc v t ∧ belonging r.A o y w) ∨
    ∃ d, Voted r o a u d

end
end Gacs.Paper.Frontier.Cradle.Splice

