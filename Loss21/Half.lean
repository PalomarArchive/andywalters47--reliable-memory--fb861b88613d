module

public import Loss21.Pin
public import Gacs.Paper.Gap15.ClockMargins
public import Gacs.Paper.S19.AnchorCost

/-! Both halves lie under one W₁ test at the actual anchor.
Two strikes across the margins would be farther apart in time
than two pixels in the same removed island. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical
noncomputable section
set_option maxRecDepth 4200
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

variable {s : Level} {g : Goal} {j : MachineStage g} {o : ℤ} {b r t v : Time}

theorem loss_room (j : MachineStage g) :
    (Nineteen.lookback j.s:Time) + 56000001*j.s.high ≤ j.s.next.high :=
  anchor_room j.s (le_trans (by decide) (Assembly.receiver.room g))

theorem interior_long (j : MachineStage g) (b : Time) :
    b+60000000*j.s.high+halfRead j.s/2+32*j.s.high < b+halfRead j.s := by
  have room : 400000000 ≤ j.s.plan.R := le_trans (by decide) (Assembly.receiver.room g)
  have large : 400000000 ≤ j.s.Q :=
    room.trans (Nat.le_self_pow (by omega : j.s.n+2 ≠ 0) _)
  have bound : (120000064:Time)*j.s.high < halfRead j.s := by
    unfold halfRead
    exact mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by norm_num : (120000064:Time) < 400000000) (by exact_mod_cast large))
      ((limits j.s).2.2.1.trans_le (limits j.s).2.2.2.1)
  rw [← NNReal.coe_lt_coe] at bound ⊢
  push_cast at bound ⊢
  linarith only [bound]

private theorem half_margin (s : Level) : 32*s.high ≤ halfRead s :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast (le_trans (by decide : 32 ≤ 210) (stages s).1)) zero_le

theorem GapDates.protection {e : j.New} (gap : GapDates j e.x r e.v)
    (wide : j.flanked e.x e.a) :
    j.protectedBand e.x e.a (r+32*j.s.high) (r+Nineteen.lookback j.s-32*j.s.high) := by
  apply j.flank_watch wide (by rw [sub_self,abs_zero];positivity)
  · have early : e.a < r+2*j.s.next.high :=
      (le_self_add.trans_lt e.late).trans_le gap.recent
    have more : 3*j.s.high ≤ 32*j.s.high :=
      mul_le_mul_of_nonneg_right (by norm_num) zero_le
    rw [add_right_comm r]
    exact add_lt_add_of_lt_of_le early more
  have late : r+Nineteen.lookback j.s-32*j.s.high ≤ e.a+2*j.s.next.high :=
    (tsub_le_self.trans gap.finish).trans e.soon
  have span : 3*j.s.high ≤ j.s.next.high :=
    (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 56000001) zero_le).trans
      (le_add_self.trans (loss_room j))
  exact (add_le_add late span).trans_eq (by ring)

theorem GapDates.clean_half {e : j.New} (gap : GapDates j e.x r e.v)
    (wide : j.flanked e.x e.a) :
    ∃ b, HalfClean j e.x r b := by
  have paid := gap.protection wide
  rw [two_halves,←add_assoc] at paid
  by_cases left : j.clearBand e.x (r+32*j.s.high) (r+halfRead j.s-32*j.s.high)
  · exact ⟨r,.inl rfl,left⟩
  unfold Stage.clearBand at left
  push Not at left
  obtain ⟨y,site,t,early,late,hit⟩ := left
  refine ⟨r+halfRead j.s,.inr rfl,?_⟩
  rintro z inside u low high bad
  have up := late.trans (add_le_add_left
    (tsub_le_tsub_right (le_self_add : r+halfRead j.s ≤ r+halfRead j.s+halfRead j.s) _) _)
  have down : r+32*j.s.high < u+3*j.s.high :=
    (add_le_add_left le_self_add _).trans_lt low
  have near := (j.near_hit paid ⟨site,early,up,hit⟩ ⟨inside,down,high,bad⟩).2.1
  have margin : 32*j.s.high ≤ r+halfRead j.s := (half_margin j.s).trans le_add_self
  have short : t ≤ r+halfRead j.s :=
    late.trans ((add_le_add_right (mul_le_mul_of_nonneg_right
      (by norm_num : (3:Time) ≤ 32) zero_le) _).trans_eq (tsub_add_cancel_of_le margin))
  have enough : t+15*j.s.high+3*j.s.high ≤ r+halfRead j.s+32*j.s.high := by
    rw [add_assoc t,←add_mul]
    exact add_le_add short (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  exact near.not_ge (lt_of_add_lt_add_right (enough.trans_lt low)).le

end
end Gacs.Paper.Frontier.Cradle.Glass
