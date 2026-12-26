module

public import Gacs.Paper.S17.ScarEscape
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

/-! §17.2(2). A displaced old site on a quiet column forces an incompatible origin at a true end. -/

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

open Seventeen.Locus
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
    {u w : Time} (f : funded j.s) (dates : OrderedSurvey j.s u b v)
include q f dates

/-- A column which escaped the damage cannot contain a
nonmember from the end of the previous period over any of the
actual full-row members at the observed date. -/
theorem displaced_outside
    (clear : Quiet j.s j.L j.h x u (v+60000000*j.s.high))
    (age : Mature (atCell j.A ⟨x,t⟩) (15000000*j.s.Q))
    (past : b ≤ t) (last : t ≤ v+60000000*j.s.high)
    (on : k < j.s.Q) : x ≠ Nineteen.place j.s e.y k := by
  intro eq
  have h : u+j.s.high < b := by
    have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
    apply lt_of_lt_of_le _ (le_self_add.trans dates.stop)
    exact add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
  have span := last.trans dates.bound
  have read := j.quiet_see clear dates.begun (le_self_add.trans h.le) (past.trans last)
  have limit : 15000000*j.s.Q ≤ lossJ j.s :=
    (old_delay (n:=0) (show 25*0 ≤ j.s.Q by simp)).2
  have prior := ((j.quiet_column clear dates.begun).short last).old_role
    (j.protocol f).table j.orders span age limit h past read
  apply prior.2
  rw [eq]
  exact ((q.land.base b ⟨le_self_add.trans q.land.near.le,le_rfl⟩).1.2.2 k on).2

omit q f dates in
/-- A 96-step walk which did not land on a body pitch was
already within 96 of an actual end. Its colony index differs
from that of that body and has a full inward inspection. -/
theorem outer_side {o y : ℤ} {r : Bool}
    (on : k < j.s.Q) (h : Approach j.A o (Nineteen.place j.s e.y k) y t r 96)
    (miss : ∀ l < j.s.Q, y ≠ Nineteen.place j.s e.y l) :
    o ≠ e.y ∧ Outer j.s e.y (Nineteen.place j.s e.y k) (!r) := by
  let g := (k:ℤ)+96*sign r
  have eq : y=e.y+g*j.s.B := by
    unfold g
    rw [h.reach,Nineteen.place]
    ring
  have outside : ¬innerAddr j.s g := by
    intro fit
    apply miss g.toNat (by have := fit.2; omega)
    rwa [Nineteen.place,Int.toNat_of_nonneg fit.1]
  constructor
  · intro same
    have now := h.base
    change Nineteen.place j.s e.y k-Locus.residue j.A (Nineteen.place j.s e.y k) t*j.s.B=o at now
    rw [same] at now
    unfold Nineteen.place at now
    have agree : Locus.residue j.A (Nineteen.place j.s e.y k) t = (k:ℤ) := by
      apply mul_right_cancel₀ (show (j.s.B:ℤ) ≠ 0 by exact_mod_cast (limits j.s).2.1.ne')
      unfold Nineteen.place
      omega
    apply outside
    have inside := h.inner
    rw [agree] at inside
    exact inside
  intro l cost
  have size := reach_modulus j.s
  refine ⟨(k:ℤ)+(l:ℤ)*sign (!r),?_,?_,?_⟩
  · unfold Locus.ray Nineteen.place
    simp only
    ring
  all_goals
    unfold g at outside
    cases r <;> simp only [sign,innerAddr,center,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false] at outside ⊢ <;> omega
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
