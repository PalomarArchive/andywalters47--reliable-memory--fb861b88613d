module

public import Gacs.Paper.Frontier.ShelterSafe
public import Gacs.Paper.S17.RecoveryLong

/-! §20.2. Read the predecessor on the last grid point before the
second capture. Its own paid lookback covers attribution, even
if that second capture did not change the decoded value. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Cycle.Shelter
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical
noncomputable section
attribute [local instance] Gacs.Paper.Frontier.Shift.stored
open Stage Stage.Pending Gap15
set_option maxRecDepth 3800
set_option maxHeartbeats 950000

theorem predecessorCost (s : Level) :
    6*s.high + attribSpan s + Nineteen.lookback s + 1 + 62000000*s.high ≤
      (bridgeLimit s:Time)*s.high := by
  have one : 1 ≤ s.high := by
    have pos := (scales_pos s.plan.large s.n).2.2
    unfold Level.high
    exact_mod_cast pos
  have scale : attribUnits+2+6+1+62000000 ≤ 10000000000000 := by decide
  have n : 6 + attribUnits*s.Q + 2*s.Q + 1 + 62000000 ≤ bridgeLimit s := by
    have h := Nat.mul_le_mul_right s.Q scale
    simp only [add_mul] at h
    have sz := (stages s).1
    unfold bridgeLimit
    omega
  apply (add_le_add (add_le_add le_rfl one) le_rfl).trans
  calc
    _ = (((6 + attribUnits*s.Q + 2*s.Q + 1 + 62000000:ℕ):Time))*s.high := by
      unfold Nineteen.lookback attribSpan destruction attribUnits tau Level.high
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) zero_le

theorem predecessor {D : Design} {δ : ℝ} {j : Stage D δ} (p : j.Pending)
    {w v a b : Time} (d : p.Record p.v w v)
    (late : ¬p.roomAt w) (s : p.Successive a b w) (t : Time)
    (edge : a < t+(6*j.s.high+attribSpan j.s)) : p.a < t+2*j.s.next.high := by
  obtain ⟨n,eq,paid⟩ := p.earlier_grid d.word.1.1.1 late
  have first : p.u ≤ (n:Time) := le_self_add.trans (le_self_add.trans paid)
  have prior : (n:Time) < w := lt_of_lt_of_eq (lt_add_one _) eq
  obtain ⟨u,k,old⟩ := p.recalled first (prior.le.trans d.order)
  have before : a ≤ n := s.repeated.past.le.trans (p.on_previous eq s.repeated.step s.repeated.recorded)
  have same : u = a := by
    apply le_antisymm
    · by_contra! h
      exact (old.order.trans_lt prior).ne
        (s.next u h (old.order.trans (prior.le.trans d.order)) old.word.1.1)
    exact le_of_not_gt fun h => old.no_new h before s.repeated.old.1.1
  subst u
  have long : p.u+(6*j.s.high+attribSpan j.s)+Nineteen.lookback j.s < n := by
    apply lt_of_add_lt_add_right (a:=1)
    rw [eq]
    apply lt_of_add_lt_add_right (a:=62000000*j.s.high)
    refine lt_of_le_of_lt ?_ (lt_of_not_ge late)
    simpa only [add_assoc] using add_le_add_right (predecessorCost j.s) p.u
  have tail : k ≤ a+2*j.s.next.high := old.word.1.2.2.1
  have recent : (n:Time) < k+Nineteen.lookback j.s := old.last.2.1
  have low := lt_of_add_lt_add_right (long.trans recent)
  have hi := low.trans (tail.trans_lt (add_lt_add_left edge _))
  rw [add_right_comm t] at hi
  exact (le_self_add.trans p.watched.2.2.1).trans_lt (lt_of_add_lt_add_right hi)

end
end Gacs.Paper.Frontier.WorkBand.Cycle.Shelter

