module

public import Gacs.Paper.Frontier.DuetSealedCone

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {w : Time}

open Fifteen Gap15
namespace Doom

open Seventeen.Locus
variable {j}



/-- The actual last supported retirement before a retrospective capture.
The middle pitch is excluded because it might not yet have reached
its exit call on the last instant of a truncated observation. -/
structure Resting (j : Stage p e) (o : ℤ) (b c v : Time) : Prop where
  time : v ∈ Set.Icc b c
  short : c ≤ expiry j.s v
  row : members j.r j.h o v
  cold : coldRow j o v
  shutAt : ∀ t ∈ Set.Icc v c, ∀ i : ℕ, (i:ℤ) ≠ center j.s →
    belonging j.A o (Nineteen.place j.s o i) t →
    shut (stateRow j.r j.h o t i)

def RestGoal : Prop :=
  ∀ {p : Design} {δ : ℝ} {j : Stage p δ} {o : ℤ} {a b c : Time} {k : ℕ},
    Lift21.wideEnough ≤ j.s.plan.R → j.RimStrip o a b k →
    a+2817*j.s.high < b → ¬j.belowAt o k b → j.rimClear o a c →
    (∀ t ∈ Set.Icc b c, supportedAt j o t) → b ≤ c → agreed j o b →
    ∃ v, Resting j o b c v

end Doom
end Stage
end
end Gacs.Paper.Frontier

