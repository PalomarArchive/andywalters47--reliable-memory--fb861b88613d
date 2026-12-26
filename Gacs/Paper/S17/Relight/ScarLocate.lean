module

public import Gacs.Paper.S17.Relight.ScarRival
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

/-! §17.2. Every stale offer is within two pitches of its target. Its issuer sits in the inclusive central exception and lost eligibility at one real switch. -/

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

open Control
/-- The recorded donor read costs up to two upper dwells.
A visible Member wish cannot be justified by an untested
old preparatory state. -/
theorem dated_rival (seen : seenLetter j.M.L (j.h x t)) (survey : viewed j.A x t)
    (late : j.s.high ≤ t) (offer : (j.portal.repair (j.h x t)).wish false = .member) :
    ∃ u, u < t ∧ t < u+2*j.s.high ∧ canGive (j.portal.repair (j.h x u)) true := by
  have live : (j.A.F (j.h x t)).kind.live := (p.observed j.n _).mp seen
  obtain ⟨u,before,lag,read⟩ := recent_input j.ground survey live late
  have past := previous_donor (j.physical (atTime j.h u) x _ read) live.1 offer
  exact ⟨u,before,lag,past⟩

namespace Chain
variable {r : Rims j.s}
/-- This is a boundary test of the *old and current* states at a
single pitch in the opening. It is only needed when the opening
contains the last address allowed to offer back to the left. -/
def LostBid (j : Stage p d) (o : ℤ) (r : Rims j.s) (a b : Time) : Prop :=
  ∃ (n m : ℕ) (v t : Time), r.L ≤ n ∧ n < m ∧ m ≤ n+2 ∧ m < r.R ∧
    (m:ℤ) ≤ center j.s + (delta:ℤ) ∧ center j.s + (delta:ℤ) < r.R ∧
    a ≤ v ∧ v < t ∧ t < v+2*j.s.high ∧ t ≤ b ∧
    ¬member j.A (Seventeen.baseAt j.A o n) t ∧
    let z := Seventeen.baseAt j.A o m
    canGive (j.portal.repair (j.h z v)) true ∧
    (j.portal.repair (j.h z t)).wish false = .member ∧
    ¬canGive (j.portal.repair (j.h z t)) true

theorem locate_rival {e : j.RecoveryWindow} {c l : Time} {z : ℤ}
    (w : Seventeen.Fence j.fields (e.opening r) e.y 45 l c b)
    (held : Seventeen.Fence.border j.A (e.opening r) e.y 45 c b)
    (early : c+5632*j.s.high ≤ a)
    (way : r.rightward = true) (lo : r.L ≤ i) (hi : i < r.R)
    (absent : ¬member j.A (Seventeen.baseAt j.A e.y i) t)
    (late : a+2*j.s.high ≤ t) (stop : t ≤ b)
    (after : Seventeen.baseAt j.A e.y i < z)
    (before : z < Seventeen.baseAt j.A e.y i + 3*j.M.B)
    (seen : seenLetter j.M.L (j.h z t))
    (bid : (j.portal.repair (j.h z t)).wish false = .member)
    (gone : ¬canGive (j.portal.repair (j.h z t)) true) :
    LostBid j e.y r a b := by
  have loc : Seventeen.around j.A (e.opening r) 45 z := by
    refine ⟨_,RecoveryWindow.in_opening lo hi,?_⟩
    change |z-Seventeen.baseAt j.A e.y i| ≤ (45:ℤ)*j.M.B
    rw [abs_le];omega
  have atT : a ≤ t := le_self_add.trans late
  have read := w.scans _ loc _ ⟨le_self_add.trans (w.warm.le.trans (le_self_add.trans (early.trans atT))),stop⟩
  have day : j.s.high ≤ t := by
    rw [two_mul] at late
    exact le_add_self.trans (le_add_self.trans late)
  obtain ⟨v,vt,lateV,paid⟩ := dated_rival seen read day bid
  have av : a ≤ v := le_of_add_le_add_right (late.trans lateV.le)
  have live : member j.A z v := paid.1
  have high := right_limit paid
  have eq := donor_column w held loc (early.trans av) (vt.le.trans stop) live
  let h := (j.A.F (j.h z v)).addr.val
  have order : (i:ℤ) < h := by
    by_contra! fail
    apply after.not_ge
    rw [eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_right fail (by positivity : (0:ℤ) ≤ j.M.B)) _
  have limit : h ≤ center j.s + (delta:ℤ) := high
  simp only [Rims.rightward,ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at way
  have near : h < (i:ℤ)+3 := by
    by_contra! fail
    apply before.not_ge
    rw [eq]
    change e.y+(i:ℤ)*j.M.B+3*j.M.B ≤ _
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right fail (by positivity : (0:ℤ) ≤ j.M.B)) _
  have atK : z = Seventeen.baseAt j.A e.y h.toNat := by
    change z = e.y+(h.toNat:ℤ)*j.M.B
    rw [Int.toNat_of_nonneg (by omega)]
    exact eq
  refine ⟨i,h.toNat,v,t,lo,by omega,by omega,by omega,by omega,way,av,vt,lateV,stop,absent,?_⟩
  rw [atK] at paid bid gone
  exact ⟨paid,bid,gone⟩
end Chain
end Stage

end
end Gacs.Paper.Frontier
