module

public import Gacs.Paper.Frontier.TraverseCross

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)

/-- Fund all stops, including the final simultaneous meeting, out of
the single upper period allowed by the original downward test. -/
theorem fare (j : Stage p δ) (big : 2*SelfOrg.cost ≤ p.plan.R) (n : ℕ) :
    (n:Time)+4*j.M.P.upper+((j.s.Q+1:ℕ):Time)*budget j ≤
      (SelfOrg.due p.plan j.n n:Time) := by
  have k : 4+(Q p.plan.R j.n+1)*1000000100 ≤ hiFactor p.plan.R j.n := by
    have h := (period_factors p.plan.large j.n).2
    have q : 1 ≤ Q p.plan.R j.n := by
      have a := (stages j.s).1
      change 1 ≤ j.s.Q
      omega
    have bound : 20000000000 * Q p.plan.R j.n ≤ p.plan.R * Q p.plan.R j.n :=
      Nat.mul_le_mul_right _ (le_trans (by decide) big)
    omega
  unfold budget SelfOrg.due
  rw [Nat.cast_add n,Eleven.upper,Nat.cast_mul]
  apply le_trans (b:=(n:Time)+(j.M.P.upper *
    ((4+(Q p.plan.R j.n+1)*1000000100:ℕ):Time)))
  · change (n:Time)+4*j.M.P.upper+((Q p.plan.R j.n+1:ℕ):Time)*(1000000100*j.M.P.upper)
      ≤ _
    push_cast
    exact le_of_eq (by ring)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr k) zero_le) _

theorem entry : EntryGoal := by
  intro p δ j big fill fronts _ x n clean top _ _ _ _ _ _
  obtain ⟨z,q,near,day,early,on⟩ := anchor top
  have limit := fare j big n
  have span : |z-x| ≤ (j.s.Q:ℤ)*j.M.B := by
    change |z-x| ≤ (j.s.next.B:ℤ) at near
    rwa [(limits j.s).1,Nat.cast_mul] at near
  have pos : 0 < j.M.P.upper := by
    have h := (limits j.s)
    exact h.2.2.1.trans_le h.2.2.2.1
  have time : j.M.P.upper < (n:Time)+4*j.M.P.upper := by
    exact (show j.M.P.upper < 4*j.M.P.upper by
      simpa using mul_lt_mul_of_pos_right (by norm_num : (1:Time) < 4) pos).trans_le le_add_self
  have touch : touches (shown p.orbit) j.w j.n z q :=
    ⟨z,_,by unfold SelfOrg.across; simpa using (scales_pos p.base.plan.large j.n).1,
      j.display.mpr ⟨on,rfl⟩⟩
  exact marchTo clean fill fronts j.s.Q near span le_self_add time limit
    (hold clean fill near early (day.trans le_self_add) (le_self_add.trans limit)
      (occupied_controls _ _ _ _ touch))

end Traverse

end
end Gacs.Paper.Frontier
