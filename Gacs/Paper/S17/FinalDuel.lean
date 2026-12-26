module

public import Gacs.Paper.S17.FinalSpan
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

/-! §17.2. Keep the measured physical discrepancy and all genuine opportunities to switch. -/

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

/-- The physical row at the closing attempt. -/
def plate (j : Stage p d) (x : ℤ) (u : Time) := Seventeen.row j.A x u

/-- If filled components remain distinct, the blocked pair
has every geometric and timing certificate below for the
entire observation period, at the actual switch times. -/
structure Duel (j : Stage p d) (x : ℤ) (k : ℕ) (a b : Time) : Prop where
  L : 45 ≤ k
  R : k+46 < j.s.Q
  period : a+3119*j.s.high ≤ b
  range : 2000000 < j.s.U
  life : ∀ n < j.s.Q, MemberRun j.A (Seventeen.baseAt j.A x n) a b
  pos : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q, (plate j x w n).addr.val = n
  low : ∀ w ∈ Set.Icc a b, ∀ n < j.s.Q, (plate j x w n).age.on < j.s.U-1
  paired : ∀ w ∈ Set.Icc a b, ∀ n, n+1 < j.s.Q → n ≠ k → joint j.A x w n
  ready : ∀ w ∈ Set.Icc a b, Matched (plate j x w k) (plate j x w (k+1)) true
  apart : ∀ w ∈ Set.Icc a b, ¬joint j.A x w k
  near : ∀ w ∈ Set.Icc a b,
    let f := plate j x w
    (f k).age.on ≤ (f (k+1)).age.on+300100 ∧
    (f (k+1)).age.on ≤ (f k).age.on+300100

end Chain
namespace RecoveryWindow.Urgent
open Chain
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s} {u w z : Time}
include q

/-- Each actual lip has paid for every possible offset
change since the last intact snapshot. -/
theorem lip_shift (shape : e.Rising r v b) (seen : e.planted r a z)
    (stop : z ≤ e.v) (short : z ≤ b+100000*j.s.high)
    (when₀ : w ∈ Set.Icc b z) (edge : flank (j:=j) r k) :
    (plate j e.y b k).age.on ≤ (plate j e.y w k).age.on+150002 ∧
    (plate j e.y w k).age.on ≤ (plate j e.y b k).age.on+150002 := by
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have life := q.standing shape.cover edge ⟨ab.trans (when₀.1.trans when₀.2),stop⟩ seen
  exact drift (life.during ab when₀.1 when₀.2)
    (fun s l => (seen _ edge _ ⟨ab.trans l.1,l.2.trans when₀.2⟩).2)
    (when₀.2.trans short)

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier

