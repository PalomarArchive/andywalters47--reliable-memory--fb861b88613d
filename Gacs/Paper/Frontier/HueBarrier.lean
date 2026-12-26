module

public import Gacs.Paper.Frontier.CradleCapture
public import Gacs.Paper.Frontier.CradleFamily
public import Gacs.Paper.Frontier.HueCarryGoal
public import Gacs.Paper.Frontier.DuetGermLife

/-! §21.12. Reduction of `LocalInk` to two lower statements.
`Barrier` is about physical colours only: no complete writing row of the
wrong colour before the upper start. `Header` is about the decoded word only:
it carries the physical colour of its first member. Both are hypotheses here. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
open Nineteen

/-- Every complete one-colour writing row in the region has the message colour. -/
def Barrier {p : Design} {δ : ℝ} (R : Rise p δ) : Prop :=
  ∀ {o : ℤ} {v u : Time} {d : Bool},
    inner R o → byStart R u → Studio (lower R) o v u d → d = R.m.msg 0

/-- The decoded colour of an early or emerging birth is the physical
colour of the first member at that moment. -/
def Header {p : Design} {δ : ℝ} (R : Rise p δ) : Prop :=
  ∀ {o : ℤ} {b : Time}, inner R o → byStart R b →
    Ten.birth (level R).M.L (level R).h o b →
    (b ≤ (level R).M.P.upper ∨
      Ten.emerging (level R).M.L (level R).M.B (level R).h o (level R).M.P.lower b) →
    (level R).hue ((level R).h o b) = (atCell (lower R).A ⟨pitch (lower R) o 0,b⟩).color

/-- Every member displayed at an upper birth has the message colour. -/
theorem member_ink (g : Goal) (R : Rise (Assembly.receiver.design g) g.val)
    (init : (lower R).startBirth) (run : Stage.evaluated Assembly.receiver g (lower R))
    (barrier : Barrier R) {o : ℤ} {b : Time} (near : inner R o) (date : byStart R b)
    (birth : Ten.birth (level R).M.L (level R).h o b) {i : ℕ} (site : i < (lower R).s.Q) :
    (atCell (lower R).A ⟨pitch (lower R) o i,b⟩).color = R.m.msg 0 := by
  have funds : funded (lower R).s :=
    affordable ((show 400000000 ≤ 2*SelfOrg.cost by decide).trans (Assembly.receiver.large g))
  obtain ⟨y,z,a,u,zb,_,uz,_,warm,_,full⟩ := family g R funds init run near date birth i site
  have before : byStart R u := uz.le.trans (zb.trans date)
  have lag : a+(lower R).s.high < u := by
    refine lt_of_le_of_lt ?_ warm
    gcongr
    exact le_mul_of_one_le_left zero_le (by norm_num)
  obtain ⟨v,studio⟩ := gather R funds init near before lag full
  exact barrier near before studio

theorem local_ink (g : Goal) (R : Rise (Assembly.receiver.design g) g.val)
    (init : (lower R).startBirth) (run : Stage.evaluated Assembly.receiver g (lower R))
    (barrier : Barrier R) (header : Header R) : LocalInk R := by
  intro x near t date birth source
  have site : 0 < (lower R).s.Q := by have := (stages (lower R).s).1; omega
  exact (header near date birth source).trans
    (member_ink g R init run barrier near date birth site)

#print axioms local_ink
end
end Gacs.Paper.Frontier.Cradle.Splice
