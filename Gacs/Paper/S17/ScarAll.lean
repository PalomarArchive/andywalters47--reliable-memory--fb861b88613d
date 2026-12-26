module

public import Gacs.Paper.S17.ScarPrior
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

/-! §17.2(1–2) → the age condition of the two physical service fronts. True ends included. -/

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
    (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
include q f init big

set_option maxRecDepth 4096 in
/-- Any nonmember at any true pitch, even an endcell, is at
least 6464 ages below the final age. Only the two actual
landing dwells and the single centered island are used. -/
theorem after_clearance (on : k < j.s.Q)
    (date : t ∈ Set.Icc (v+51190*j.s.high) (v+60000000*j.s.high))
    (other : ¬member j.A (Seventeen.baseAt j.A e.y k) t)
    (live : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).kind.live) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val + 6463 < j.s.U-1 := by
  by_contra! old
  obtain ⟨u,dates⟩ := q.paid_dates f init big
  have stock : Mature (atCell j.A ⟨Nineteen.place j.s e.y k,t⟩) 6463 :=
    ⟨live,other,old⟩
  by_cases clear : Quiet j.s j.L j.h (Nineteen.place j.s e.y k) u (v+60000000*j.s.high)
  · have width : 6463 ≤ 15000000*j.s.Q := by have := q.core.size; omega
    exact q.displaced_outside f dates clear ⟨live,other,stock.age.trans (Nat.add_le_add_left width _)⟩
      ((q.land.drySide.le.trans le_self_add).trans date.1) date.2 on rfl
  obtain ⟨y,o,r,w,route,late,last,quiet,aged,origin⟩ :=
    q.displaced f dates on clear date stock
  have earlier : b ≤ w := q.land.drySide.le.trans (le_self_add.trans late)
  have stamp := last.trans date.2
  have outside := fun l => q.displaced_outside f dates quiet aged earlier stamp (k:=l)
  obtain ⟨diff,edge⟩ := outer_side on route outside
  obtain ⟨z,early,win,present⟩ := paid_presence f (q.inspection f dates on edge clear)
  exact q.reverse_gap f dates on route diff quiet aged origin earlier stamp early win present

/-- Actual RepairSite.age for any candidate gap, any contact
order, either lost end and any delayed service start within
the existing observation reserve. -/
theorem paid_age {u : Time} {r : Rims j.s}
    (later : v+45490*j.s.high ≤ u) (last : j.warmEnd u r ≤ v+60000000*j.s.high) :
    ∀ k, r.L ≤ k → k < r.R →
      Seventeen.young j.A (Seventeen.baseAt j.A e.y k) (purged j.A u) (j.warmEnd u r) := by
  intro k _ kr t d₀ d₁ other live
  have begin₀ : v+51190*j.s.high ≤ purged j.A u := by
    rw [show v+51190*j.s.high=v+45490*j.s.high+5700*j.s.high by ring]
    exact add_le_add_left later _
  exact (Nat.le_add_right _ _).trans_lt
    (q.after_clearance f init big (kr.trans_le r.inside)
      ⟨begin₀.trans d₀,d₁.trans last⟩ other live)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
