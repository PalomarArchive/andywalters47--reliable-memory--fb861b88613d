module

public import Gacs.Paper.S17.FinalHeight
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

/-! §17.2. Inspect switched sites together to exclude changes of sign at a persistent dispute. -/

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


namespace Duel
variable (q : Duel j x k a b)
include q

/-- Time motion of one endpoint of a pair grid. The active read may
precede the grid point, and the neighbour may have changed first. -/
theorem motion {y : ℤ} (on : n < j.s.Q)
    (g : PairGrid j.A.h (Seventeen.baseAt j.A x n) y a b)
    (first : m < g.n) :
    |axis (plate j x (g.date (m+1)) n) - axis (plate j x (g.date m) n)| ≤ 2 := by
  let z := Seventeen.baseAt j.A x n
  have run := q.life _ on
  have left : g.date m ∈ Set.Icc a b :=
    ⟨(g.point first.le).1,(g.point first.le).2.1⟩
  have right : g.date (m+1) ∈ Set.Icc a b :=
    ⟨(g.point first).1,(g.point first).2.1⟩
  have paid : |offset (plate j x (g.date m) n).age
      (plate j x (g.date (m+1)) n).age| ≤ 1 := by
    change |offset (j.A.F (j.h z (g.date m))).age (j.A.F (j.h z (g.date (m+1)))).age| ≤ 1
    by_cases change : j.h z (g.date (m+1)) = j.h z (g.date m)
    · rw [change,(offset_zero _ _).mpr rfl]
      decide
    obtain ⟨w,called,eq⟩ := PairGrid.active (A:=j.A) g run first change
    have came := run.live _ left
    unfold member at came
    rw [←eq] at came
    have move := j.unit_on (j.physical (atTime j.h w) z _ called.called)
      came (run.live _ right)
    change |offset (j.A.F (j.A.h z w)).age
      (j.A.F (j.h z (g.date (m+1)))).age| ≤ 1 at move
    rw [eq] at move
    exact move
  have diff := age_span paid (q.low _ left _ on) (q.low _ right _ on)
  rw [q.placed _ on right,q.placed _ on left,abs_le]
  omega

/-- Consecutive simultaneous updates cannot swap the two orders. -/
theorem same_sign
    (g : PairGrid j.A.h (Seventeen.baseAt j.A x k) (Seventeen.baseAt j.A x (k+1)) a b)
    (first : m ≤ g.n) :
    let low u := axis (plate j x u k) < axis (plate j x u (k+1))
    low (g.date m) ↔ low a := by
  dsimp only
  induction m with
  | zero => rw [g.first]
  | succ m ih =>
    have hp := Nat.le_of_succ_le first
    have r := q.R
    have L := q.motion (by omega) g first
    have R := q.motion (n:=k+1) (by omega) g.swap first
    simp only [PairGrid.swap] at R
    have l := g.point hp
    have h := g.point first
    have z := q.separate ⟨l.1,l.2.1⟩
    have y := q.separate ⟨h.1,h.2.1⟩
    rw [← ih hp]
    rw [abs_le] at L R
    omega
end Duel
end Chain
end Stage

end
end Gacs.Paper.Frontier
