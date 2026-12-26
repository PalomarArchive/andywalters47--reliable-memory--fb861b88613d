module

public import Gacs.Paper.Frontier.Handover
public import Gacs.Paper.Gap15.Margin

/-! G → F, 16.1 and 19.5. Include the entire attribution interval for both candidate rows in the time part of the active direct test. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- Two decoder windows plus the paid attribution interval
cost at most one upper work period. -/
theorem history_paid (funds : Gap15.funded s) :
    2*(Nineteen.lookback s:Time) + Gap15.attribSpan s ≤ s.next.high := by
  have cost : (2*2 + Gap15.attribUnits)*s.Q ≤ hiFactor s.plan.R s.n := by
    have low := funds.fit.2.2
    have compare : Eleven.U s.plan.R s.n ≤ hiFactor s.plan.R s.n := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ _)) le_rfl
    rw [Twelve.elapsed s] at compare
    have step : 2*2+Gap15.attribUnits ≤ Gap15.shrinkAges := by decide
    exact (Nat.mul_le_mul_right _ step).trans
      ((show Gap15.shrinkAges*s.Q ≤ s.U by omega).trans
        ((Nat.le_mul_of_pos_left _ (by decide : 0 < p₁)).trans compare))
  change _ ≤ ((Eleven.upper s.plan.R (s.n+1):ℕ):Time)
  rw [Eleven.upper]
  calc
    _ = ((Eleven.upper s.plan.R s.n * ((2*2+Gap15.attribUnits)*s.Q):ℕ):Time) := by
      unfold Nineteen.lookback Gap15.attribSpan Gap15.destruction Gap15.attribUnits tau Level.high Level.Q
      push_cast
      ring
    _ ≤ _ := Nat.cast_le.mpr (Nat.mul_le_mul_left _ cost)

/-- A guarded read tests its entire §16.1 past back through
the other possible stamp, with the endpoint conventions of W₀. -/
theorem history_inside (funds : Gap15.funded s)
    (start : a < b+Nineteen.lookback s) (finish : b ≤ a+2*s.next.high)
    (recent : b < v+Nineteen.lookback s) (now : v ≤ b)
    (prior : t ≤ v+3*s.high) (cost : v < t+Gap15.attribSpan s) :
    Ten.active s.next.high a t := by
  have d := history_paid funds
  unfold Ten.active
  rw [two_mul] at d
  constructor
  · apply lt_of_lt_of_le start
    calc
      _ ≤ t+(Gap15.attribSpan s+((Nineteen.lookback s:Time)+Nineteen.lookback s)) := by
        rw [← add_assoc,← add_assoc]
        exact add_le_add_left (recent.le.trans (add_le_add_left cost.le _)) _
      _ ≤ _ := by
        rw [add_comm (Gap15.attribSpan s),two_mul]
        exact add_le_add_right (d.trans le_self_add) _
  · have q : 3 ≤ (2:Time)*s.Q := by
      exact_mod_cast (show 3 ≤ 2*s.Q by have := (stages s).1; omega)
    have f : 3*s.high ≤ s.next.high := by
      apply le_trans _ (history_paid funds)
      have h : 3*s.high ≤ (Nineteen.lookback s:Time) := by
        unfold Nineteen.lookback
        push_cast
        exact mul_le_mul_of_nonneg_right q zero_le
      rw [two_mul]
      exact h.trans (le_self_add.trans le_self_add)
    calc
      _ ≤ (a+2*s.next.high)+s.next.high :=
        prior.trans (add_le_add (now.trans finish) f)
      _ = _ := by ring

end
end Gacs.Paper.Frontier
