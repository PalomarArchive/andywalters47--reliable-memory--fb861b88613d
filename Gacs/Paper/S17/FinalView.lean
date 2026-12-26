module

public import Gacs.Paper.S17.FinalArm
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

/-! §17.2. Both shoulder views read the worn marks on the actual letters. -/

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


/-- The pulse read of the controller, with neither its bits nor
its visibility inferred from the desired later outcome. -/
abbrev signal (j : Stage p d) (x : ℤ) (k : ℕ) (r : Bool) (n : ℕ) (u : Time) :=
  Control.pulseRead (j.readControl (pointAt j x k r n) u)

namespace Duel
variable (q : Duel j x k a b)
include q

/-- The selected lattice position supplies all the marked bits
of the side, including direction, sign and physical color. -/
theorem observe {y : ℤ} (r : Bool) (le : n ≤ 43) (h : t ∈ Set.Icc a b)
    (pos : Gap15.near j.A (pointAt j x k r n) dir = y) (peer : member j.A y t)
    (hue : (j.markAt (pointAt j x k r n) t).color = (j.markAt y t).color) :
    (signal j x k r n t).adjacent dir ∧
    (signal j x k r n t).side dir = j.markAt y t := by
  have life := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2)
  have m : member j.A (Gap15.near j.A (pointAt j x k r n) dir) t := pos.symm ▸ peer
  obtain ⟨adj,eq⟩ := j.contact_on (hue.trans (congrArg (fun z => (j.markAt z t).color) pos).symm) (life.live _ h) m (life.tests _ h)
  refine ⟨adj,?_⟩
  change (j.readControl (pointAt j x k r n) t).side dir = _ at eq
  change markedData ((j.readControl (pointAt j x k r n) t).side dir).2 = _
  rw [eq]
  exact congrArg (fun z => j.markAt z t) pos

/-- The rear side is a paired arm cell on every read. -/
theorem rear (r : Bool) (le : n ≤ 42) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r n t)) (!r) ∧
    (signal j x k r n t).side (!r) = j.markAt (pointAt j x k r (n+1)) t := by
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n+1 ≤ 44)).2)
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h pos (run.live t h) bond.2.2.2.1
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r n t).side (!r)).toCell _
  rw [eq]
  exact bond

/-- A nontip position sees its paired predecessor on every read. -/
theorem fore (r : Bool) (le : n ≤ 42) (h : t ∈ Set.Icc a b) :
    Thirteen.paired (rows (signal j x k r (n+1) t)) r ∧
    (signal j x k r (n+1) t).side r = j.markAt (pointAt j x k r n) t := by
  obtain ⟨pos,bond⟩ := q.arm (n:=n) r (by omega) h
  have rev : Gap15.near j.A (pointAt j x k r (n+1)) r = pointAt j x k r n := by
    rw [←pos]
    simpa using j.opposite_pitch (pointAt j x k r n) (!r)
  have run := q.life _ (Nat.lt_of_succ_lt (q.inside r (by omega : n ≤ 44)).2)
  obtain ⟨adj,eq⟩ := q.observe r (by omega) h rev (run.live t h) (Eq.symm bond.2.2.2.1)
  refine ⟨⟨adj,?_⟩,eq⟩
  change siblings _ ((signal j x k r (n+1) t).side r).toCell _
  rw [eq]
  have back := Thirteen.swap _ _ _ bond
  rw [Bool.not_not] at back
  exact back

end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
