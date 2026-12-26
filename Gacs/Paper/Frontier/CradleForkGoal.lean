module

public import Gacs.Paper.Frontier.CradleLocal
public import Gacs.Paper.S17.InteriorSample

/-! §§16.1 and 21.12. Resolve a physical member at a birth into a continuing member or a genuine old writer, with its actual grant path. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open Nineteen SelfOrg
variable {p : Design} {δ : ℝ} (r : Stage p δ)

/-- Link the producer back through all grants. In the first case a
member of this body was already present near the earlier date. In
the second case the dated producer is still an old nonmember. -/
def Source (o y : ℤ) (a u b : Time) :=
  ∃ (z : Event) (k : ℕ), Locus.Path r.A a o z ⟨y,b⟩ k ∧ 25*k ≤ r.s.Q ∧
    z.t ∈ Set.Icc a b ∧
    ( (∃ v ∈ Set.Icc a u, belonging r.A o z.x v) ∨
      (heldFrom r.A o u z ∧ beforeFinish (atCell r.A ⟨z.x,u⟩) ∧
       Twelve.colony z.x (atCell r.A ⟨z.x,u⟩).toHead = o ∧
       Mature (atCell r.A ⟨z.x,u⟩) (768*r.s.Q)) )

def ForkGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} (r : Stage p δ) {o : ℤ} {a u b : Time} {i : ℕ},
    funded r.s → i < r.s.Q → cohort r.r r.h o b →
    Search r.s r.L r.h (Nineteen.place r.s o i) a b →
    a+r.s.high < u → u ≤ b → b+r.s.high ≤ u+(512*r.s.Q:Time)*r.s.high →
    Source r o (Nineteen.place r.s o i) a u b

end
end Gacs.Paper.Frontier.Cradle.Splice

