module

public import Gacs.Paper.S17.ApertureTime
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

/-! §17.2. Old survivors need no extra clock or terminal-age hypotheses once the exterior is retained. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q


/-- One retained crossing and the unresolved seam of each
surviving component supply all the actual sibling links. -/
theorem crossed_row {u : Time} (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (L : 0 < r.L) (R : r.R < j.s.Q)
    (cover : e.contained r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (front : Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r))
    (joined : j.seams e.y u r) (date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r)) :
    addressed j.A e.y t := by
  have current : settledAt j.A u r ≤ t := le_self_add.trans date.1
  have full := front.placed j.fills j.writesFace (j.protocol f)
    (after_rounds.trans current) date.2
  have start : v ≤ u := le_self_add.trans later
  have watch := watch_attempt q.hit q.room start last
  refine ⟨⟨⟨?_,?_⟩,?_⟩,full⟩
  · intro n on
    have m : (Seventeen.row j.A e.y t n).kind = .member := (full n on).1
    simp [m,Kind.live]
  · intro n on
    by_cases c : n+1 < r.L ∨ r.R ≤ n
    · have after := observation_starts (j:=j) (r:=r) start
      have first := (le_self_add.trans q.land.near.le).trans
        (q.land.drySide.le.trans (le_self_add.trans (after.trans date.1)))
      exact q.ridge_joint f cover on c ⟨first,date.2.trans (last.trans q.room.le)⟩
        (fun l g w h => seen l g w ⟨h.1,h.2.trans date.2⟩)
    exact component_contact f L R watch front (q.paid_age f init big later last)
      joined date on (by omega) (by omega)
  intro n on
  have z : (Seventeen.row j.A e.y t n).addr.val = n := (full n on).2
  rw [Twelve.index,z,Int.emod_eq_of_lt (by omega) (by omega)]

/-- With two retained ends no separate shoulder input is needed
even if the wider tip cone intersects the original island. -/
theorem crossed_lit {u : Time} (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (L : 0 < r.L) (R : r.R < j.s.Q)
    (cover : e.contained r) (later : v+45490*j.s.high ≤ u)
    (last : j.warmEnd u r ≤ v+60000000*j.s.high)
    (short : j.warmEnd u r ≤ b+100000*j.s.high)
    (seen : e.planted r a (j.warmEnd u r))
    (front : Crossing j.A j.issuer j.portal e.y r (purged j.A u) (j.warmEnd u r))
    (joined : j.seams e.y u r) : e.lit v := by
  have after := observation_starts (j:=j) (r:=r) (le_self_add.trans later)
  refine ⟨j.observeAt u r,after,observe_end.le.trans last,?_,
    .inl (q.framed (T:=j.warmEnd u r) r (fun k on o => (cover k on o).2.1)
      (fun k on o w h => (seen k ⟨on,o⟩ w h).1) (le_self_add.trans observe_end.le))⟩
  intro t h
  have date : t ∈ Set.Icc (j.observeAt u r) (j.warmEnd u r) :=
    ⟨h.1,h.2.le.trans observe_end.le⟩
  have bt := (q.land.drySide.le.trans le_self_add).trans (after.trans h.1)
  refine q.land.one_period f q.core q.room ⟨bt,date.2.trans last⟩
    (q.crossed_row f init big L R cover later last seen front joined date) ?_
  intro k on out _
  have ext : flank (j:=j) r k := by
    unfold outer at out
    exact ⟨on,by omega⟩
  have at' := (le_self_add.trans q.land.near.le).trans bt
  have young := q.ridge_young cover ext ⟨at',date.2.trans (last.trans q.room.le)⟩
    (date.2.trans short) (fun n g z d => seen n g z ⟨d.1,d.2.trans date.2⟩)
  have := q.core.size
  omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
