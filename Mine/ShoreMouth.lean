module

public import Mine.ShoreFace
public import Mine.WideMouth

/-! Both tests at the two faces of an opening that lies 45 pitches or more from both ends, and so the
outside stands, from `liveFaces` alone. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15 LipCount
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b t u w X T : Time} {r : Rims j.s}
namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- Both tests at the two faces, for any width, up to any date T within 1,549,000 dwells of the strike. -/
theorem mouth_shore (f : funded j.s) (cover : e.contained r) (gap : r.L+1 ≤ r.R)
    (late : 300000000002*j.s.high < b)
    (wide : 900000000000 ≤ j.s.Q) (live : e.liveFaces r a T)
    (short : T ≤ v+60000000*j.s.high) (span : T ≤ v+1529000*j.s.high) :
    e.safeMouth r v a b T := by
  intro k dir edge u w bw wT act seen
  let y := Nineteen.place j.s e.y k
  have H := high_pos j
  have ext := edge.protected.1
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have uT : u ≤ T := act.before.le.trans wT
  have stop : T ≤ e.v := short.trans q.room.le
  have au : a ≤ u := by
    have h : a+j.s.high < u+j.s.high := by
      refine lt_of_le_of_lt ?_ (bw.trans act.short)
      rw [←q.land.near,two_mul]
      exact add_le_add_right le_self_add _
    exact (lt_of_add_lt_add_right h).le
  have run := q.standing cover ext ⟨au,uT.trans stop⟩ seen
  constructor
  · intro start sync paid
    exact q.shore_age f cover gap (by have := edge.1; omega) (by have := edge.2.1; omega) wide late edge.2.2 au (uT.trans short) seen start sync paid
  intro far dying one hot bare
  obtain ⟨X,c⟩ := q.calendar late
  have Xu : X ≤ u := by
    have h : v+j.s.high < u+j.s.high := by
      refine lt_of_le_of_lt (add_le_add_right ?_ v) (far.trans act.short)
      exact le_mul_of_one_le_left zero_le (by norm_num)
    exact c.before.le.trans (lt_of_add_lt_add_right h).le
  have span' : T ≤ X+((1549000:ℕ):Time)*j.s.high := by
    have near := c.close
    rw [←NNReal.coe_le_coe] at span near ⊢; rw [←NNReal.coe_lt_coe] at H
    push_cast at *; linarith
  have link := q.marked_live f cover c wide edge live Xu uT short span' seen hot
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground
    (run.tests u ⟨au,le_rfl⟩) link).1
  exact bare.2.1 ⟨pair.1,pair.2⟩

/-- The outside stands up to T. -/
theorem planted_shore (f : funded j.s) (lane : e.Lane r) (gap : r.L+1 ≤ r.R)
    (late : 300000000002*j.s.high < b)
    (wide : 900000000000 ≤ j.s.Q) (live : e.liveFaces r a T)
    (span : T ≤ v+1529000*j.s.high) : e.planted r a T := by
  have short : T ≤ v+60000000*j.s.high :=
    span.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v)
  exact through_slots q f lane short (q.mouth_shore f lane.cover gap late wide live short span)
end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.planted_shore
