module

public import Gacs.Paper.Frontier.Dye
public import Gacs.Paper.Gap15.AreaOpening
public import Gacs.Paper.Control.Consumers

/-! G → §16.4. At an actual §15.16 exit, a later covering trace cannot enter the opened interval as a right-aligned member. -/

@[expose] public section

namespace Gacs.Paper.Frontier

open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

open Fifteen
namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The control projection supplies the actual pre-stop
germ signal needed by the strip, even after masking. -/
theorem orders : Gap15.germOrders j.A := by
  intro i z h g k w
  obtain ⟨l,b,a⟩ := j.side (x := i.center) (y := z) ⟨i,rfl,h⟩
  have v := a.germWants g k w
  exact ⟨(j.cell i.center).2.sprout,_,rfl,v.1,Control.activeGerm v,v.2.2.2.1⟩

/-- The actual inputs of the left gap exclusion in 16.4(1).
These are antecedents describing a candidate bad excursion.
The caller supplies its cover or a traceback into the strip. -/
structure Exit where
  n : ℕ
  b : Gap15.Boundary j.fields n
  face : b.Face
  left : ℤ
  right : ℤ
  bound : b.contained left right
  clear : Gap15.clearArea j.A left right (b.time 0) b.endTime
  warm : 2*j.M.P.upper ≤ b.time 0
  ends : b.endTime ≤ b.time 0+Gap15.splitDuration j.s
  long : (Gap15.radius:ℤ) ≤ b.shift n ∨ b.time 0+Gap15.splitDuration j.s ≤ b.endTime
  inner : innerAddr j.s (addrAt j.A (b.edge 0))
  base : b.baseHere 0 ≤ b.site 0

namespace Exit
variable {j} (q : j.Exit)
abbrev strip := q.b.strip (Gap15.Boundary.offsetOf 11)

/-- §15.16 exactly at the working half-open strip on the same
machine, with no remaining local rule or germ-clock hypothesis. -/
theorem opens (r : Gap15.funded j.s) :
    Gap15.Opening j.A q.strip q.b.endTime (Gap15.stopAt j.s + Gap15.splitYears) :=
  q.face.opening q.bound q.clear q.warm j.ground rfl rfl (j.protocol r)
    j.orders j.clearClock q.ends q.long q.inner q.base

/-- A covered end at the swept time cannot have a surviving
aligned Member inside this strip. This localizes the remaining
running-gap argument to transport of the cover back to the exit. -/
theorem excludes (r : Gap15.funded j.s) (x : ℤ)
    (inside : Fifteen.inside q.strip x)
    (aligned : fitsRight j.A q.strip ⟨x,q.b.endTime⟩) :
    ¬Seventeen.member j.A x q.b.endTime := by
  intro m
  have v : (atCell j.A ⟨x,q.b.endTime⟩).kind = .member := m
  have g := ((q.opens r).age x inside aligned (by simp [v, Kind.live])).1
  exact Kind.noConfusion (v.symm.trans g)

end Exit

/-- The backward proof of §16.4 needs to rule out a member
aligned inside any such exit. Following a later covered row
to this time is a separate, essential §15.12/15.17 task. -/
def protectedExit :=
  ∀ (q : j.Exit) (x : ℤ), Fifteen.inside q.strip x →
    fitsRight j.A q.strip ⟨x,q.b.endTime⟩ → ¬Seventeen.member j.A x q.b.endTime

theorem protectedExits (r : Gap15.funded j.s) : j.protectedExit :=
  fun q => q.excludes r

end Stage

end
end Gacs.Paper.Frontier
