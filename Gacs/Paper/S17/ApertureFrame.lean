module

public import Gacs.Paper.S17.ApertureFirst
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

/-! §17.2. All earlier births survive inside an initially empty protected interval. -/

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


/-- A protected strip is tested only through the proposed
fatal read. The assumptions used to construct the retained
prefix concern no events after that read. -/
structure Frame (j : Stage p d) (x : ℤ) (r : Rims j.s) (a b : Time) : Prop where
  short : b ≤ a+100000*j.s.high
  tests : j.watchedRow x a b
  walls : zeros j x r a b
  lips : mature j x r a b
  empty : ∀ n, r.L ≤ n → n < r.R → ¬member j.A (Seventeen.baseAt j.A x n) a
  ready : ∀ t ∈ Set.Icc a b, stays j x r a t → StripOn j x r a t

variable (h : Frame j x r a b)
include h

/-- A fatal read cannot predate a vacant initial pitch.
Pay the call under retention up to its own observation. -/
theorem Frame.cost (f : funded j.s) (lo : r.L ≤ k) (hi : k < r.R)
    (start : a < t) (stop : t ≤ b)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A x k) u t)
    (live : member j.A (Seventeen.baseAt j.A x k) u)
    (steady : stays j x r a u) :
    safeRead j (Seventeen.baseAt j.A x k) u := by
  have au : a ≤ u := le_of_not_gt (fun bad => h.empty k lo hi (by
    unfold member
    rw [act.held _ bad.le start]
    exact live))
  have ub := act.before.le.trans stop
  refine (h.ready _ ⟨au,ub⟩ steady).safe lo hi f ?_ ?_ au (ub.trans h.short) live
  · exact fun _ l _ e v => h.walls _ l _ e (v.trans ub)
  intro z p
  obtain ⟨w,d,col⟩ := h.lips z p
  exact ⟨w,d,col.until ((le_self_add.trans d).trans au) ub⟩

/-- All installed members survive. A first loss would
have to read an earlier prefix still retaining them all. -/
theorem Frame.held (f : funded j.s) : stays j x r a b := by
  by_contra n
  obtain ⟨t,date,k,lo,hi,sw,drop,⟨w,_,wt,old⟩,early⟩ := losing n
  have g := h.tests.checks _ (hi.trans_le r.inside) _ ⟨date.1.le,date.2⟩
  let y := Seventeen.baseAt j.A x k
  obtain ⟨u,act,m⟩ := outgoing (x:=y) wt g sw old
  have good := h.cost f lo hi date.1 date.2 act m (early u act.before)
  exact (departure (j.physical (atTime j.h u) y _ act.called) m drop).elim good.1 good.2

/-- Even the final prospective loss tests in the service
history follow from the local rules and these exterior gates. -/
theorem Frame.clear (f : funded j.s) : j.noInterruption x a b r := by
  intro k lo hi u t start stop act live
  apply h.cost f lo hi start stop act live
  have ub := act.before.le.trans stop
  exact fun i l d w e z m v g c => h.held f i l d w e (z.trans ub) m v g (c.trans ub)
end Chain
end Stage

end
end Gacs.Paper.Frontier
