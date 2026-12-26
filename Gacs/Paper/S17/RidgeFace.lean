module

public import Gacs.Paper.S17.RidgeYoung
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

/-! §17.2. The unexposed front and its true neighbor. -/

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
variable {e : j.RecoveryWindow} {r : Rims j.s} {dir : Bool}

/-- Every lip of an interior opening is an interior member.
Only the rear needs one additional pitch of inset for the load bound. -/
theorem mouth.protected (edge : mouth (j:=j) r k dir) :
    flank (j:=j) r k ∧ recessed j.s 44 k ∧ (k:ℤ) ≠ endAddr j.s dir := by
  have cut := r.le
  cases dir <;> simp [mouth,flank,recessed,endAddr] at edge ⊢ <;> omega

theorem mouth.recess (edge : mouth (j:=j) r k dir)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q) :
    recessed j.s 44 (behind k dir 1) := by
  have cut := r.le
  cases dir <;> simp [mouth,behind,recessed] at edge ⊢ <;> omega

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The facing edge is interior and a true support at every
unexposed observation of this surviving member. -/
theorem ridge_pair (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (date : t ∈ Set.Icc a e.v) (seen : e.planted r a t)
    (calm : ¬anyExposed (Control.read (j.readControl (Nineteen.place j.s e.y k) t))) :
    supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) t)) dir := by
  have ext := edge.protected.1
  have main := q.standing cover ext date seen
  have m : (j.readControl (Nineteen.place j.s e.y k) t).center.2.kind = .member :=
    main.live _ ⟨date.1,le_rfl⟩
  refine (watched_member m calm dir).resolve_right ?_
  change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = _
  rw [index,q.still_at f ext.1 main,Int.emod_eq_of_lt (by omega)
    (by change (k:ℤ) < j.s.Q; have := ext.1;omega)]
  exact edge.protected.2.2
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
