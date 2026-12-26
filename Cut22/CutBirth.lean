module

public import Cut22.GridClip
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

@[expose] public section

namespace Gacs.Paper.Contested
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

/-- In the born field of the restricted Life, neither incident edge of
a grant needs a column outside 0..108, even at a rounded end. -/
theorem birth_inside {p : Design} {d : ℝ} {j : Stage p d} {z : ℤ} {a n N u w : ℕ} {c dir : Bool}
    (band : if c then center j.s ≤ (n:ℤ)+21 ∧ (n:ℤ) ≤ center j.s+86
      else (n:ℤ) ≤ center j.s+21 ∧ center j.s ≤ (n:ℤ)+86)
    (blank : ∀ r ≤ N, ¬claim j z n (date a r)) {i : ℤ} (lo : 0 ≤ i) (hi : i < 109)
    (un : u ≤ N) (wn : w ≤ N) {k : ℤ} (ix : k = clippedLeft n c + i)
    (child : claim j z k (date a w))
    (donor : claim j z (mate k dir) (date a u))
    (g : canGive (j.fields.repair (j.A.h (pt j z (mate k dir)) (date a u))) dir)
    (rear : touch j z a u (edge (mate k dir) dir)) :
    (0 ≤ edge i dir ∧ edge i dir < 108) ∧
      (0 ≤ edge (mate i dir) dir ∧ edge (mate i dir) dir < 108) := by
  have base : k ≠ (n:ℤ) := fun eq => blank w wn (eq ▸ child)
  have giver : mate k dir ≠ (n:ℤ) := fun eq => blank u un (eq ▸ donor)
  have third : mate (mate k dir) dir ≠ (n:ℤ) := by
    intro he
    apply blank u un
    rw [←he]
    cases dir
    · exact rear.1
    · exact rear.2.1
  have orient := g.2.2.1
  change directionOK dir (j.fields.repair _).toActor.toCell at orient
  rw [j.fields.actor] at orient
  have addr : (j.A.F (j.A.h (pt j z (mate k dir)) (date a u))).addr.val = mate k dir := donor.2
  unfold directionOK towards at orient
  rw [addr] at orient
  have center₁ : center (atLevel p.base j.n) = center j.s := rfl
  cases c <;> cases dir <;>
    simp only [clippedLeft,mate,edge,delta,abs_le,ite_true,ite_false,Bool.false_eq_true,Nat.cast_ofNat] at ix band giver third orient ⊢ <;>
    omega
end
end Gacs.Paper.Contested
