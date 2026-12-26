module

public import Gacs.Paper.Frontier.CradleLocalGoal

/-! §21.12. Pay for the entire lower search, including the three future observation dwells, at each potential source. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {s : Level} {S D : Type} {A : Scene s S D}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ} {j : Bool}

open SelfOrg
variable {p : Design} {δ : ℝ}

/-- Cover the footprint about every writer address, including
the first and last, using the actual wide input at this level. -/
theorem radius (r : Rise p δ) (k : ℕ) (site : k < (lower r).s.Q)
    (near : |o-r.x| ≤ 198*Lift21.big p.plan r.n)
    (diff : 100*|z-Nineteen.place (lower r).s o k| ≤ 9*((lower r).s.next.B:ℤ)) :
    Lift21.left p.plan r.n r.x ≤ z ∧ z < Lift21.right p.plan r.n r.x := by
  let s := (lower r).s
  have step : (k:ℤ)*s.B ≤ (s.next.B:ℤ) := by
    rw [(limits s).1]
    exact_mod_cast Nat.mul_le_mul_right _ site.le
  have lo : 0 ≤ (k:ℤ)*s.B := by positivity
  change |o-r.x| ≤ 198*(s.next.B:ℤ) at near
  have pos : 0 < (s.next.B:ℤ) := by exact_mod_cast (limits s.next).2.1
  change 100*|z-(o+k*(s.B:ℤ))| ≤ 9*(s.next.B:ℤ) at diff
  have close : |z-(o+k*(s.B:ℤ))| ≤ (s.next.B:ℤ) := by omega
  rw [abs_le] at close near
  change r.x-Lift21.guard*(s.next.B:ℤ) ≤ z ∧ z < r.x+(Lift21.guard+2:ℤ)*s.next.B
  norm_num [Lift21.guard,C₂,Twelve.span₀]
  omega

theorem sight : LocalGoal := by
  intro p δ r o a t near deadline warm span k site
  refine ⟨?_,warm,span⟩
  intro z diff v upto _
  obtain ⟨l,u⟩ := radius r k site near diff
  have low : Eleven.upper p.plan.R r.n ≤ Eleven.upper p.plan.R (r.n+1) :=
    Nat.le_mul_of_pos_right _ (by have := large_factors p.plan.large r.n; omega)
  have date : v ≤ Lift21.endDate p.plan r.n := by
    simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact upto.trans (add_le_add deadline (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr low) zero_le))
  intro bad
  apply r.localInput.clean z l u v date _
  · rw [←r.localInput.level.1.2,Ten.damage_iff]
    exact bad
  exact (show (Lift21.endDate p.plan r.n:Time) <
    Lift21.Ysize p.plan r.n*(Eleven.upper p.plan.R r.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero p.plan r.n).trans_le le_add_self

end
end Gacs.Paper.Frontier.Cradle.Splice

