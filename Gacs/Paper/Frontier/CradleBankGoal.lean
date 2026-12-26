module

public import Gacs.Paper.S17.NoFreshSide

/-! §§14.8, 16 and 19.13. Recover each pitch of a first print from an actual late survivor, on either unstruck segment. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

/-- Only the physical columns between the desired pitch and the old
survivor are used. No shadow continuation past the clean segment. -/
def Sight (A : Scene s S D) (y : ℤ) (j : Bool) (i : ℕ) (a b : Time) :=
  ∀ n ≤ i, let z := y-((n:ℤ)*sign j)*s.B
           Locus.Column A z a b ∧ ∀ v ∈ Set.Icc a b, viewed A z v

/-- The observed prefix of one storage pitch. All letters have
nonmember type and the correct physical residue. A later conversion
to membership is permitted after the deadline u. -/
def Bank (A : Scene s S D) (y o : ℤ) (a u : Time) :=
  ∀ v, a+s.high < v → v ≤ u →
    Mature (atCell A ⟨y,v⟩) (lossJ s) ∧
    Twelve.colony y (atCell A ⟨y,v⟩).toHead = o ∧
    Nonempty (Locus.Holding A y v u)

/-- Every actual live-to-live call preserves physical color.
For the physical stage this is a consequence of the transition. -/
def Fixed (A : Scene s S D) :=
  ∀ w z, liveChange A w z → (A.F w).color = (A.F z).color

def Dye (A : Scene s S D) (y o : ℤ) (a u : Time) (d : Bool) :=
  Bank A y o a u ∧ ∀ v, a+s.high < v → v ≤ u → (atCell A ⟨y,v⟩).color = d

def BankGoal : Prop :=
  ∀ {s : Level} {S D : Type} {A : Scene s S D} {a b t u : Time}
    {x y o : ℤ} {i m : ℕ} {j : Bool},
    Fixed A → Table A → germOrders A → LastClock A → Purging A →
    Sight A y j i a b → b ≤ a+reachSpan s →
    Locus.Approach A o x y t j i →
    Mature (atCell A ⟨x,t⟩) m → m+1203*i+15000000*s.Q ≤ lossJ s →
    a+s.high < u → u+oldLag s i ≤ t → t ≤ b → Dye A y o a u (atCell A ⟨x,t⟩).color

end
end Gacs.Paper.Frontier.Cradle.Splice

