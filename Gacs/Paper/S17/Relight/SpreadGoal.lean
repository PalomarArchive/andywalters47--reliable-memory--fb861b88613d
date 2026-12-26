module

public import Gacs.Paper.S17.Relight.DeepUse
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. Recover from scattered, addressed survivors after any number of early deaths. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


/-- A single member has the correct absolute address. It need not
yet link to either neighbour. -/
def here (j : Stage p d) (x : ℤ) (k : ℕ) (u : Time) :=
  member j.A (Seventeen.baseAt j.A x k) u ∧
  (Seventeen.row j.A x u k).addr.val = (k:ℤ)

/-- Every position lies within n pitches of an addressed member.
This permits disconnected gaps, foreign occupants and missing ends. -/
def cover (j : Stage p d) (x : ℤ) (u : Time) (n : ℕ) :=
  ∀ k < j.s.Q, ∃ m < j.s.Q, here j x m u ∧ k ≤ m+n ∧ m ≤ k+n

/-- Only a loss after a correct address is required to be absent.
Nothing is assumed about the prior occupants or their clocks. -/
def keep (j : Stage p d) (x : ℤ) (u w : Time) :=
  ∀ k < j.s.Q, ∀ z ∈ Set.Icc u w, here j x k z →
    ∀ t ∈ Set.Icc z w, member j.A (Seventeen.baseAt j.A x k) t

def finish (j : Stage p d) (u : Time) (n : ℕ) :=
  Slow.date j u n + 41*j.s.high + 3200300*j.s.high

/-- The existing final cut test on an injured true tip only. -/
def tipBudget (e : j.RecoveryWindow) (u : Time) :=
  ∀ t ∈ Set.Ico u (u+2*j.s.high), ∀ k < j.s.Q, outer j.s k → e.tipInjury k →
    (stateRow j.r j.h e.y t k).age.on + j.s.Q/2+1 < j.s.U

/-- §17.2 → GTargets.continuity → relight. The post-clearance
witness can use any number of true seeds anywhere and need not
supply either old flank or alignment of the other occupants.
For n = 17 this reaches across 34 missing pitches in the interior
or 17 at a tip. Prove a funded date, the spacing of actual seeds,
retention of reached pitches and the tip budget, or handle later
losses directly. No conclusion about other histories is assumed. -/
def Target : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i n : ℕ} {v a b u : Time}, e.Urgent i v a b → funded j.s → j.startBirth →
    400000000 ≤ p.plan.R → u = v+45490*j.s.high →
    let first := purged j.A u
    let done := finish j first n
    done+2*j.s.high ≤ v+60000000*j.s.high →
    cover j e.y first n → keep j e.y first (done+2*j.s.high) →
    tipBudget e done → e.lit v

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
