module

public import Gacs.Paper.S17.ApertureEdge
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

/-! §17.2. Actual observations still needed inside an active rising strip. -/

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

variable {r : Rims j.s}

/-- An interior promise only about a terminal transition. It also
covers the first call sampled just before the start of this strip. -/
def noInterruption (j : Stage p d) (x : ℤ) (a b : Time) (r : Rims j.s) :=
  ∀ k, r.L ≤ k → k < r.R → ∀ u t, a < t → t ≤ b →
    PhysicalRead j.A (Seventeen.baseAt j.A x k) u t →
    member j.A (Seventeen.baseAt j.A x k) u →
    let h := j.readControl (Seventeen.baseAt j.A x k) u
    ¬(Control.ending h ∧ (Control.cells h).center.doomed = true) ∧
    ¬(h.center.2.death.dying = true ∧ h.center.2.death.wait.val = 1 ∧
       (Control.purgeHere h ∨ Control.marksKill h))

/-- A continuously eligible protected interval can lose its
member only at one of those calls, even at a fractional date. -/
theorem retained_inside (watch : j.watchedRow x a b) (live : j.noInterruption x a b r)
    (low : r.L ≤ k) (high : k < r.R) (start : a ≤ v) (_stop : v ≤ b)
    (present : member j.A (Seventeen.baseAt j.A x k) v) (next : v ≤ t) (end' : t ≤ b) :
    member j.A (Seventeen.baseAt j.A x k) t := by
  let y := Seventeen.baseAt j.A x k
  by_contra d
  obtain ⟨w,bw,wt,sw,dead,old⟩ := firstExit (x:=y)
    (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite
    next present d
  have initial := start.trans_lt bw
  have safe := watch.checks k (high.trans_le r.inside) _ ⟨initial.le,wt.trans end'⟩
  obtain ⟨u,read,mem⟩ := outgoing (x:=y) bw safe sw (fun _ h => old _ h.1 h.2)
  have no := live k low high u w initial (wt.trans end') read mem
  exact (departure (j.physical (atTime j.h u) y _ read.called) mem dead).elim no.1 no.2

/-- The support still needed for a donor on a truly missing
turn, before restricting to the old members of that component. -/
def backingAt (j : Stage p d) (x : ℤ) (a : Time) (r : Rims j.s) :=
  ∀ k, k < r.length → workingAt j.A x r a k → missingAt j.A x r a k →
    ∀ t, rounds j.A a k ≤ t → t ≤ rounds j.A a (k+1) →
    ∀ n < delta, rearRow j.A x r k n t

namespace RecoveryWindow
/-- Components of the remaining post-strike service, all on
the same actual history and held period. No post-strike row,
domain, or successful assignment is postulated. -/
structure Service (e : j.RecoveryWindow) (r : Rims j.s) (v a b u : Time) : Prop where
  edge : e.noThird r v a b (j.warmEnd u r)
  interior : j.noInterruption e.y (purged j.A u) (j.warmEnd u r) r
  requests : e.issuing r u
  rear : j.backingAt e.y (purged j.A u) r
  meet : j.seams e.y u r
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
