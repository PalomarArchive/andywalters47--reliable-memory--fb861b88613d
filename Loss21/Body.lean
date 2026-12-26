module

public import Loss21.Half
public import Gacs.Paper.S19.Continuity

/-! A restored physical cohort at any interior date supplies a
candidate strictly inside the empty structural lookback. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 1000000
variable {g : Goal} {j : MachineStage g} {o : ℤ} {b r t v : Time}

theorem HalfClean.reserve (clear : HalfClean j o r b) (inside : InteriorDate j.s b t) :
    Nineteen.reserve j.s j.L j.h o t := by
  have ready : b+32*j.s.high+56000001*j.s.high ≤ t := by
    rw [add_assoc,←add_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans inside.1
  have endAt : t ≤ b+halfRead j.s-32*j.s.high := le_tsub_of_add_le_right inside.2
  rintro q early late ⟨y,loc,bad⟩
  have before := lt_of_add_lt_add_right (ready.trans_lt early)
  refine clear.2 y ?_ q (before.trans_le le_self_add)
    (late.trans (add_le_add_left endAt _)) bad
  rw [Ten.in_I] at loc
  simp only [Bool.false_eq_true,ite_false] at loc
  change 10*o-1*(j.s.next.B:ℤ) ≤ 10*y ∧ 10*y < 10*o+11*(j.s.next.B:ℤ) at loc
  unfold Stage.reach
  omega

theorem GapDates.missing (gap : GapDates j o r v) (clear : HalfClean j o r b) :
    MissingBody j o b := by
  intro t inside row
  obtain ⟨u,ut,near,stamp⟩ :=
    Nineteen.cohort.latest (M:=j.M) row j.ground.regular rfl rfl rfl j.ground.tests
      (clear.reserve inside)
  have bounds : r ≤ b ∧ b+halfRead j.s ≤ r+Nineteen.lookback j.s := by
    rw [two_halves,←add_assoc]
    rcases clear.1 with rfl|rfl
    · exact ⟨le_rfl,le_self_add⟩
    exact ⟨le_self_add,le_rfl⟩
  have prior : b+j.s.high ≤ t := by
    have h : j.s.high ≤ 60000000*j.s.high :=
      le_mul_of_one_le_left zero_le (by norm_num)
    exact (add_le_add_right h _).trans inside.1
  have pos := (limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1
  have strict := lt_add_of_pos_right t (show 0 < 32*j.s.high by positivity)
  exact gap.gap u (bounds.1.trans_lt (lt_of_add_lt_add_right (prior.trans_lt near)))
    (ut.trans_lt (strict.trans_le (inside.2.trans bounds.2))) stamp

theorem GapDates.loss {e : j.New} (gap : GapDates j e.x r e.v)
    (wide : j.flanked e.x e.a) :
    BodyLoss j e.x r e.v := by
  obtain ⟨b,clean⟩ := gap.clean_half wide
  exact ⟨gap,b,clean,gap.missing clean⟩

end
end Gacs.Paper.Frontier.Cradle.Glass
