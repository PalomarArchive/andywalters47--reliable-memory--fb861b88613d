module

public import Mine.TracesTurn
public import Mine.LinkStatic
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

/-! The fact `pair` of `RefillFacts`: whatever a refill is linked to, away from the cut, is a member. A member
is linked to a live non-member only when it has age 0 and the other the last age, and no live non-member of
the row is that old after the clearing. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k : ℕ} {a b c t v w : Time}
  {e : j.RecoveryWindow} {r : Rims j.s}

theorem Urgent.pair_holds (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (lane : e.Bay r) (kl : r.L ≤ k) (kr : k < r.R)
    (hw : w ≤ v+60000000*j.s.high) (h : e.Refill v k a t w) : h.peers := by
  intro s inner o date meet
  have ll := lane.l
  have hh := lane.h
  have room : 0 < k := by omega
  have on : k < j.s.Q := by omega
  have on' : Support.walk s k 1 < j.s.Q := by
    cases s <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have eq := step_beside (j:=j) (x:=e.y) (dir:=s) room
  have ow : o ≤ v+60000000*j.s.high := date.2.trans (h.act.before.le.trans hw)
  have lo : v+51190*j.s.high ≤ o := (dawn_late j v).trans (h.after.le.trans date.1)
  have here : ¬endCell s (j.markAt (Seventeen.baseAt j.A e.y k) o).toHead := by
    unfold endCell index at inner ⊢
    rw [j.stored f h.run date.1 date.2,←j.stored f h.run h.run.first le_rfl]
    exact inner
  by_contra no
  rw [eq] at no
  unfold contact at meet
  rw [eq] at meet
  have lx := (q.row_tests on ow).legal j.ground (j.protocol f).table (.inl rfl) lo le_rfl meet.1
  have ly := (q.row_tests on' ow).legal j.ground (j.protocol f).table (.inl rfl) lo le_rfl meet.2.1
  have step : place (j.occupant (Seventeen.baseAt j.A e.y (Support.walk s k 1)) o) =
      place (j.occupant (Seventeen.baseAt j.A e.y k) o)+sign s := by
    rcases meet.2.2.1 with g|g
    · exact (Twelve.boundary s _ _ g.2.1).mpr here
    exact g.address
  have old := (mixed_ages lx ly meet step (h.run.live o date) no).2
  have young := q.after_clearance f init big on' ⟨lo,ow⟩ no meet.2.1
  exact ((Nat.le_add_right _ _).trans_lt young).ne old
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.pair_holds
