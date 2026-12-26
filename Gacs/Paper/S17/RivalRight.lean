module

public import Gacs.Paper.S17.RivalColumn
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

/-! §17.2. Exclusion of a paid contrary wish at a genuine waiting pitch. -/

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


/-- A leftward wish over a missing pitch would have to
originate at a real earlier member strictly between that pitch
and the right lip. Such a member cannot yet have been born. -/
theorem StripOn.opposed {e : j.RecoveryWindow} {c l : Time} {z : ℤ}
    (g : StripOn j e.y r a b) (f : funded j.s)
    (wall : rightLip j e.y r a b)
    (w : Seventeen.Fence j.fields (e.opening r) e.y 45 l c b)
    (held : Seventeen.Fence.border j.A (e.opening r) e.y 45 c b)
    (early : c+5632*j.s.high ≤ a)
    (way : r.rightward = true) (lo : r.L ≤ i) (hi : i < r.R)
    (absent : ¬member j.A (Seventeen.baseAt j.A e.y i) t)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ b)
    (after : Seventeen.baseAt j.A e.y i < z)
    (before : z < Seventeen.baseAt j.A e.y i + 3*j.M.B)
    (seen : seenLetter j.M.L (j.h z t))
    (bid : (j.portal.repair (j.h z t)).wish false = .member) : False := by
  have loc : Seventeen.around j.A (e.opening r) 45 z := by
    refine ⟨_,in_opening lo hi,?_⟩
    change |z-Seventeen.baseAt j.A e.y i| ≤ (45:ℤ)*j.M.B
    rw [abs_le];omega
  have atT : a ≤ t := le_self_add.trans late
  have read := w.scans _ loc _ ⟨le_self_add.trans (w.warm.le.trans (le_self_add.trans (early.trans atT))),stop⟩
  have day : j.s.high ≤ t := by
    rw [two_mul] at late
    exact le_add_self.trans (le_add_self.trans late)
  obtain ⟨v,vt,lateV,live,high⟩ := earlier_donor seen read day bid
  have av : a ≤ v := le_of_add_le_add_right (late.trans lateV.le)
  have eq := donor_column w held loc (early.trans av) (vt.le.trans stop) live
  let h := (j.A.F (j.h z v)).addr.val
  have order : (i:ℤ) < h := by
    by_contra! fail
    apply after.not_ge
    rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right fail (by positivity : (0:ℤ) ≤ j.M.B)) _
  have far : h < r.R := by
    simp only [Rims.rightward,ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at way
    exact high.trans_lt way
  have atK : z = Seventeen.baseAt j.A e.y h.toNat := by
    change z = e.y+(h.toNat:ℤ)*j.M.B
    rw [Int.toNat_of_nonneg (by omega)]
    exact eq
  rw [atK] at live
  exact g.no_right (by omega : r.L ≤ h.toNat) (by omega) f wall way lo
    (by omega) absent av vt.le stop live
end Chain
end Stage

end
end Gacs.Paper.Frontier
