module

public import Gacs.Paper.S17.ApertureTests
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

/-! §17.2. The two true late rising exteriors, with the exceptional charge localized to the fatal call. -/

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
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- Geometry of a late rising incident with one clear pitch to
spare at either edge. The narrowest and end incidents remain separate. -/
structure Rising (e : j.RecoveryWindow) (r : Rims j.s) (v b : Time) : Prop where
  L : 46 ≤ r.L
  R : r.R+46 ≤ j.s.Q
  gap : r.L < r.R
  cover : e.contained r
  late : e.u+800000000020*j.s.high ≤ v
  rise : ∀ k, lip (j:=j) r k → 150024 ≤ (stateRow j.r j.h e.y b k).age.on
  outer : ∀ k dir, mouth (j:=j) r k dir →
    ∃ m, e.shielded m ∧ recessed j.s 44 m ∧ (if dir then m=k+1 else k=m+1)

/-- Only a third real death at a tested edge needs exclusion.
The first two, the actual new member grant, a positive contact
and the waiting times all have to be on this same history. -/
def noThird (e : j.RecoveryWindow) (r : Rims j.s) (v a b t : Time) :=
  ∀ k dir m (u w z y s h : Time) d, mouth (j:=j) r k dir →
    e.shielded m → (if dir then m=k+1 else k=m+1) → b+778*j.s.high < h →
    e.planted r a h →
    (∃ r' : Rims j.s, 46 ≤ r'.L ∧ r'.R + 46 ≤ j.s.Q ∧ e.contained r' ∧
      mouth (j:=j) r' m dir ∧ e.collapse r' m a b u) →
    FailedGrant j (Nineteen.place j.s e.y m) v h d u w z y s →
    supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir →
    ∀ l ∈ Set.Ioc h t, PhysicalRead j.A (Nineteen.place j.s e.y k) h l →
      member j.A (Nineteen.place j.s e.y k) l

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- The initial and renewed death records precede the exact final
call. This implication uses the current fast rate unconditionally. -/
theorem held_by_edge (f : funded j.s) (z : e.Rising r v b)
    (short : t ≤ b+100000*j.s.high) (last : t ≤ v+60000000*j.s.high)
    (avoid : e.noThird r v a b t) : e.planted r a t := by
  have rise (k) (h : lip (j:=j) r k) :=
    le_trans (show 150003 ≤ 150024 by decide) (z.rise k h)
  have stop := last.trans q.room.le
  refine q.against_departure (c₀:=258) (.inl rfl) f z.cover z.L z.R z.late stop short
    last rise z.outer ?_
  intro k dir m u w v' y s h d edge g _ side ht past death bill _ pair
  have tip : lip (j:=j) r k := by
    refine ⟨edge.protected.1,?_⟩
    have eq := edge.2.2
    split at eq
    · exact .inl eq
    exact .inr eq
  have high := q.rise_inside edge g side (rise k tip)
  have price := q.original_price f z.cover z.L z.R z.gap edge g side high z.late
    (ht.le.trans stop) (ht.le.trans short) past bill
  have record := q.original_loss f z.cover z.L z.R z.gap edge g side high z.late
    (ht.le.trans stop) (ht.le.trans short) past bill
  obtain ⟨l,time,read,lost⟩ := death
  exact lost (avoid k dir m u w v' y s h d edge g side price past record bill pair l time read)

end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
