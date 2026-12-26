module

public import Middle22.Pin
public import Middle22.CentreStay
public import Middle22.RuleLends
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

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Fifteen Gap15 Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false

/-- A bay around the whole scar, at most one pitch wider than it on each side. -/
structure Snugly {p : Design} {d : ℝ} {j : Stage p d} (e : j.RecoveryWindow) (r : Rims j.s) : Prop where
  bay : e.Bay r
  gap : r.L < r.R
  first : ∃ k < j.s.Q, e.scar k ∧ k ≤ r.L+1
  last : ∃ k < j.s.Q, e.scar k ∧ r.R ≤ k+2

/-- Off both ends, one of the slots 1 to 54 is still in a bay around the scar. -/
def BayStill : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearEnds e → ¬e.lit v → ∃ r', Snugly e r' ∧ ∃ n, 1 ≤ n ∧ n ≤ 54 ∧ e.Still r' a v n

/-- The same for strikes of 20 or 21 pitches only. -/
def WideStill : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearEnds e → wide e → ¬e.lit v → ∃ r', Snugly e r' ∧ ∃ n, 1 ≤ n ∧ n ≤ 54 ∧ e.Still r' a v n

/-- The outside of a bay one pitch wider than the scar on each side stands to the end of slot 55. -/
def BayStands : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearEnds e → ¬wide e → ∃ r', Snugly e r' ∧ e.planted r' a (lastDate55 j v)

/-- The support rule, for the machines of the theorem. -/
def RuleLends : Prop := ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.Lends

theorem bay_still_of_rule (lends : RuleLends) (stands : BayStands) (tight : WideStill) : BayStill := by
  intro g j init e req i v a b r rem off dark
  by_cases small : wide e
  · exact tight g j init e req rem off small dark
  have large := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have paid := Stage.paid (Assembly.receiver.room g) j
  obtain ⟨r',shape,out⟩ := stands g j init e req rem off small
  have dl : dusk55 j v ≤ lastDate55 j v := (dusk_last55 j v) ▸ le_self_add
  have q := rem.toUrgent
  exact ⟨r',shape,q.bay_still_lent paid init large shape.bay out (lends g j)
    (q.bay_settled_dry endDuel paid init large shape.bay shape.gap
      (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
      (fun k o z y => out k o z ⟨y.1,y.2.trans dl⟩) dark)⟩

/-- The support rule of this machine. -/
theorem lends_of_rule : RuleLends := by
  intro g j x u t dir seen made live deep spent
  exact j.rule_lends seen made live deep spent

/-- Under that bound no strike is 20 pitches long. Adapted from FRESH's `span_of_inlet`. -/
theorem narrow_of_twelve (span : HitTwelve) {g : Goal} {j : Stage (Assembly.receiver.design g) g.val}
    (e : j.RecoveryWindow) : ¬wide e := by
  rintro ⟨k,l,_,⟨u,t,A,L⟩,⟨z,w,D,R⟩,far⟩
  have close := span e A D
  have pos : (0:ℤ) < j.s.B := by exact_mod_cast (limits j.s).2.1
  have gap : (k:ℤ)*j.s.B+19*j.s.B ≤ (l:ℤ)*j.s.B := by
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by omega) pos.le
  rw [abs_lt] at close
  simp only [Ten.in_I,ite_true,Nineteen.place] at L R
  omega
end
end Gacs.Paper.Frontier.GTargets
