module

public import Gacs.Paper.S17.FinalMotion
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

/-! §17.2. Use the physical heights to orient the two correction pulses. -/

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
namespace Chain
open RecoveryWindow
variable {r : Rims j.s} {dir : Bool} {n : ℕ} {u : Time}


/-- Index an arm by distance behind the tip. The direction
is the side on which the cell sees the disputed interface. -/
def tooth (k : ℕ) (r : Bool) (n : ℕ) := if r then k-n else k+1+n

def pointAt (j : Stage p d) (x : ℤ) (k : ℕ) (r : Bool) (n : ℕ) :=
  Seventeen.baseAt j.A x (tooth k r n)

def resolve (j : Stage p d) (x : ℤ) (k : ℕ) (a : Time) (r : Bool) :=
  if r then decide (axis (plate j x a k) < axis (plate j x a (k+1)))
  else !decide (axis (plate j x a k) < axis (plate j x a (k+1)))

def up (j : Stage p d) (x : ℤ) (k : ℕ) (a : Time) (r : Bool) (t : Time) (n : ℕ) :=
  signed (resolve j x k a r) (axis (plate j x t (tooth k r n)))

namespace Duel
variable (q : Duel j x k a b)
include q

/-- Locate an arbitrary real observation on a commonOn grid.
Both endpoint values agree with a single named instant. -/
theorem stable (date : t ∈ Set.Icc a b) :
    let low u := axis (plate j x u k) < axis (plate j x u (k+1))
    low t ↔ low a := by
  let l := Seventeen.baseAt j.A x k
  let r := Seventeen.baseAt j.A x (k+1)
  have v := q.R
  have run := q.life k (by omega)
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite l r run.first
  obtain ⟨n,le,h,y⟩ := recorded (j:=j) g run date
  have left : plate j x (g.date n) k = plate j x t k := congrArg Marked.toCell h
  have right : plate j x (g.date n) (k+1) = plate j x t (k+1) := congrArg Marked.toCell y
  dsimp only
  rw [← left, ← right]
  exact q.same_sign g le

/-- The sign read at the tip is the advertised one throughout.
It is determined by the existing clock order at the beginning. -/
theorem inclined (date : t ∈ Set.Icc a b) (r : Bool) :
    let f := plate j x t
    3 ≤ jump (resolve j x k a r) (f (tooth k r 0)) (f (tooth k (!r) 0)) := by
  have age := q.near t date
  have range := q.range
  have gap := q.separate date
  have h := q.stable date
  dsimp only at h age gap ⊢
  by_cases c : axis (plate j x a k) < axis (plate j x a (k+1))
  all_goals
    cases r <;> simp [tooth,resolve,c] <;>
      rw [jump_liftOn (s:=j.s) (represents_self _) (represents_self _) (by omega) (by omega)] <;>
      unfold axis at gap h c <;> simp [Seventeen.potential,signed] <;> omega

end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
