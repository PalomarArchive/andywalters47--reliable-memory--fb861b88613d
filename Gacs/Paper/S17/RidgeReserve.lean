module

public import Gacs.Paper.S17.RidgeToll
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

/-! Price all three lives before allowing an exterior failure. -/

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


/-- The age reserve on the first sheltered neighbor costs exactly
one unit of the landing reserve at the lip. -/
theorem rise_inside {dir : Bool}
    (edge : mouth (j:=j) r k dir) (g : e.shielded m)
    (side : if dir then m=k+1 else k=m+1)
    (rise : 150003 ≤ (stateRow j.r j.h e.y b k).age.on) :
    150002 ≤ (stateRow j.r j.h e.y b m).age.on := by
  have clear := q.land.base b ⟨le_self_add.trans q.land.near.le,le_rfl⟩
  have links := clear.1.2.1.2
  cases dir
  · change k=m+1 at side
    have on := edge.protected.1.1
    subst k
    rcases links m on with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  change m=k+1 at side
  subst m
  rcases links k g.1 with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega

/-- Two retained zero lips, with an additional clear pitch on
the attacked side, cannot retreat before an original and a fresh
death at that pitch, followed by the old lip's own measured service. -/
theorem hold_period {c : Time} (rate : fundedLip j.s c)
    (f : funded j.s) (cover : e.contained r)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q) (gap : r.L < r.R)
    (late : e.u+800000000020*j.s.high ≤ v) (stop : t ≤ e.v)
    (time : t ≤ b+100000*j.s.high) (fin : t ≤ v+60000000*j.s.high)
    (rise : ∀ k, lip (j:=j) r k → 150003 ≤ (stateRow j.r j.h e.y b k).age.on)
    (outer : ∀ k dir, mouth (j:=j) r k dir →
      ∃ m, e.shielded m ∧ recessed j.s 44 m ∧ (if dir then m=k+1 else k=m+1))
    (credit : t ≤ b+((2+c)+260+c)*j.s.high) :
    e.planted r a t := by
  refine q.against_meter rate f cover L R late stop time fin rise outer ?_
  intro k dir m u w z y s h d edge g _ side ht past bill buffer _
  have tip : lip (j:=j) r k := by
    refine ⟨edge.protected.1,?_⟩
    have eq := edge.2.2
    split at eq
    · exact .inl eq
    exact .inr eq
  have high := q.rise_inside edge g side (rise k tip)
  obtain ⟨r',_,_,paid,mouth',_,before,h₀,d₀,_,_,old,_,final⟩ :=
    q.original_loss f cover L R gap edge g side high late (ht.le.trans stop)
      (ht.le.trans time) past bill
  have hw := (d₀.2.trans_le before.2).trans bill.birth.before
  have wt := hw.trans ((le_self_add.trans_lt bill.first).trans
    (bill.endRead.before.trans (le_self_add.trans_lt buffer)))
  have atLimit := wt.trans ht
  have first := q.reservation rate f paid mouth' late (atLimit.le.trans stop)
    (atLimit.le.trans time) old le_rfl d₀.1.le (q.fresh_death g.1 g.2.1)
    (q.fresh_slow g.1 g.2.1) final
  rw [add_mul,add_mul,←add_assoc,←add_assoc] at credit
  have out := (add_lt_add_left ((add_lt_add_left (first.trans hw) _).trans
    (bill.first.trans bill.endRead.before)) _).trans buffer
  exact ht.not_ge (credit.trans out.le)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
