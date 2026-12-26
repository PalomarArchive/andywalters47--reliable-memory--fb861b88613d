module

public import Mine.LipStep
public import Mine.LipHold
public import Mine.LipRay
public import Mine.LipDeep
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

/-! §17.2. The setting for the bound across an opening. Columns l to r, at most 24 apart. The two outer
columns on each side are never lost and stay linked to each other. Up to X the whole row is linked and
unmarked, from E on every test is good, and E is at most 23 dwells after X. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ}

/-- The outer two columns on either side. -/
def onRim (l r m : ℕ) := m = l ∨ m = l+1 ∨ m+1 = r ∨ m = r

structure Frame (j : Stage p d) (y : ℤ) (l r : ℕ) (a X E T : Time) : Prop where
  wide : l+3 ≤ r
  short : r ≤ l+24
  left : 0 ≤ l
  right : r < j.s.Q
  warm : a+2*j.s.high ≤ X
  order : X ≤ E
  brief : E ≤ X+23*j.s.high
  /-- Before the strike: members in their places, linked and unmarked. -/
  old : ∀ t ∈ Set.Icc a X, ∀ m, l ≤ m → m ≤ r →
    member j.A (baseAt j.A y m) t ∧ (plate j y t m).addr.val = (m:ℤ) ∧ (plate j y t m).frozen.val = 0
  linked : ∀ t ∈ Set.Icc a X, ∀ m, l ≤ m → m < r → joint j.A y t m
  tests : ∀ m, l ≤ m → m ≤ r → ∀ t ∈ Set.Icc E T, guard j.M j.h (baseAt j.A y m) t true
  /-- The outer columns, at all dates. -/
  rim : ∀ m, onRim l r m → MemberRun j.A (baseAt j.A y m) a T
  seat : ∀ m, onRim l r m → ∀ t ∈ Set.Icc a T, (plate j y t m).addr.val = (m:ℤ)
  pairL : ∀ t ∈ Set.Icc a T, joint j.A y t l
  pairR : ∀ t ∈ Set.Icc a T, joint j.A y t (r-1)
  top : ∀ m, onRim l r m → ∀ t ∈ Set.Icc a T, (plate j y t m).age.on+4*j.s.Q < j.s.U
  /-- A paid mark on an outermost column has its source on the inner side. -/
  homeL : ∀ t ∈ Set.Icc a T, 0 < (j.data (baseAt j.A y l) t).syncWait.val →
    ¬points (plate j y t l).frozen false
  homeR : ∀ t ∈ Set.Icc a T, 0 < (j.data (baseAt j.A y r) t).syncWait.val →
    ¬points (plate j y t r).frozen true

/-- The clocks of the two outermost columns stay as close as a linked row would keep them. -/
def RimBound : Prop :=
  ∀ {p : Design} {d : ℝ} {j : Stage p d} {y : ℤ} {l r : ℕ} {a X E T : Time}, funded j.s →
    Frame j y l r a X E T → ∀ t ∈ Set.Icc X T, |axis (plate j y t l)-axis (plate j y t r)| ≤ (r:ℤ)-l
end
end Gacs.Paper.Frontier.Stage
