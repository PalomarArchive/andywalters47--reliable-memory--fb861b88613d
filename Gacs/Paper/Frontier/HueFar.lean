module

public import Gacs.Paper.Frontier.HueCover

/-! §21.12. The clean ground and the old colors of the wide window, out to 1790 upper bodies from its middle. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ}

/-- `sight` for every body of the wide window. -/
theorem dryFar (R : Rise p δ) {o : ℤ} {t : Time} (near : |o-R.x| ≤ 5370*Lift21.big p.plan R.n)
    (date : byStart R t) :
    ∀ v ≤ t, ∀ i < (lower R).s.Q,
      deepPast (lower R).s (lower R).L (lower R).h (Nineteen.place (lower R).s o i) v := by
  intro v vt k site z diff u upto _
  let s := (lower R).s
  have step : (k:ℤ)*s.B ≤ (s.next.B:ℤ) := by
    rw [(limits s).1]
    exact_mod_cast Nat.mul_le_mul_right _ site.le
  have lo : 0 ≤ (k:ℤ)*s.B := by positivity
  change |o-R.x| ≤ 5370*(s.next.B:ℤ) at near
  have pos : 0 < (s.next.B:ℤ) := by exact_mod_cast (limits s.next).2.1
  change 100*|z-(o+k*(s.B:ℤ))| ≤ 9*(s.next.B:ℤ) at diff
  have close : |z-(o+k*(s.B:ℤ))| ≤ (s.next.B:ℤ) := by omega
  have inside : Lift21.left p.plan R.n R.x ≤ z ∧ z < Lift21.right p.plan R.n R.x := by
    rw [abs_le] at close near
    change R.x-Lift21.guard*(s.next.B:ℤ) ≤ z ∧ z < R.x+(Lift21.guard+2:ℤ)*s.next.B
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega
  have low : Eleven.upper p.plan.R R.n ≤ Eleven.upper p.plan.R (R.n+1) :=
    Nat.le_mul_of_pos_right _ (by have := large_factors p.plan.large R.n; omega)
  have last : u ≤ Lift21.endDate p.plan R.n := by
    simp only [Lift21.endDate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact upto.trans (add_le_add (vt.trans date)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr low) zero_le))
  intro bad
  apply R.localInput.clean z inside.1 inside.2 u last _
  · rw [←R.localInput.level.1.2,Ten.damage_iff]
    exact bad
  exact (show (Lift21.endDate p.plan R.n:Time) <
    Lift21.Ysize p.plan R.n*(Eleven.upper p.plan.R R.n:Time) by
      exact_mod_cast Time19.Chase.paidToZero p.plan R.n).trans_le le_add_self

theorem startBefore (R : Rise p δ) : byStart R (start p.plan R.n) := by
  apply Nat.cast_le.mpr
  rw [start,start,rise_succ]
  exact Nat.mul_le_mul_left _ le_self_add

/-- `firstStill` out to 1790 bodies. -/
theorem stillFar (R : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R) (init : (lower R).startBirth)
    {y : ℤ} (dist : |y-R.x| ≤ 5370*Lift21.big p.plan R.n) :
    Still (lower R) y (start p.plan R.n) := by
  have ratio : ((lower R).s.Q:ℤ)*(lower R).s.B = (lower R).s.next.B := by
    exact_mod_cast (limits (lower R).s).1.symm
  have wide : 1000*((lower R).s.B:ℤ) ≤ (lower R).s.next.B := by
    rw [←ratio]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 1000 ≤ (lower R).s.Q by have := reach_modulus (lower R).s;omega))
      (by positivity)
  have pos : 0 < ((lower R).s.B:ℤ) := by exact_mod_cast (limits (lower R).s).2.1
  change |y-R.x| ≤ 5370*((lower R).s.next.B:ℤ) at dist
  refine ⟨strip_guard R (dist.trans (by
    change 5370*((lower R).s.next.B:ℤ) ≤ 5400*((lower R).s.next.B:ℤ);omega)) (startBefore R),?_⟩
  intro z near u earlier seen
  refine quietAt (j:=lower R) big init le_rfl ?_ (earlier.trans_lt (startupCap _ _)) seen
  intro w bound v order
  refine strip_guard R ?_ (startBefore R) v (order.trans earlier)
  have a := abs_sub_le w z R.x
  have c := abs_sub_le z y R.x
  change |z-y| ≤ 2*((lower R).s.B:ℤ) at near
  change |w-z| ≤ ((3000:ℕ):ℤ)*((lower R).s.B:ℤ) at bound
  change |w-R.x| ≤ 5400*((lower R).s.next.B:ℤ)
  norm_num at bound
  omega

/-- `strip_past` out to 1790 bodies. -/
theorem pastFar (R : Rise p δ) (big : 2*SelfOrg.cost ≤ p.plan.R) (init : (lower R).startBirth)
    {l h : ℤ} (strip : StartStrip R l h) :
    ∀ y, |y-R.x| ≤ 5370*Lift21.big p.plan R.n → ∀ v : Time, v ≤ start p.plan R.n →
      (lower R).present y v → (y+((lower R).M.B:ℤ) ≤ l ∨ h ≤ y) →
      (lower R).hue ((lower R).h y v) = R.m.msg 0 := by
  intro y near v past current outside
  obtain ⟨on,same⟩ := hold (lower R) big (stillFar R big init near) past current
  have wide : 23*B p.plan.R R.n ≤ B p.plan.R (R.n+1) := (Eleven.step p.plan.large R.n).bigW
  unfold Lift21.big at near
  rw [abs_le] at near
  have blue := strip y (by
    change R.x-Lift21.guard*(B p.plan.R (R.n+1):ℤ) ≤ y
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) (by
    change y+(B p.plan.R R.n:ℤ) ≤ R.x+(Lift21.guard+2:ℤ)*B p.plan.R (R.n+1)
    norm_num [Lift21.guard,C₂,Twelve.span₀]
    omega) outside
  have ink := blue.1.2.2 y (start p.plan R.n) _ (by
    unfold SelfOrg.across
    rw [sub_self,abs_zero]
    exact (show (0:ℤ) < B p.plan.R R.n by exact_mod_cast (scales_pos p.plan.large R.n).1))
    ⟨le_rfl,by
      have h : 0 < (Eleven.upper p.plan.R R.n:Time) := by exact_mod_cast (scales_pos p.plan.large R.n).2.2
      exact lt_add_of_pos_right _ (mul_pos (by positivity) h)⟩ ((lower R).display.mpr ⟨on,rfl⟩)
  exact same.symm.trans ((p.color R.n _).symm.trans (congrFun ink 0))

/-- From `start n` to `start (n+1)` there are fewer than 2265 lower periods of the next level. -/
theorem growthSpan (R : Rise p δ) :
    (start p.plan (R.n+1):Time) ≤ start p.plan R.n + 2265*(lower R).s.next.low := by
  have t := p.plan.tight (R.n+1)
  have e : start p.plan (R.n+1) ≤ start p.plan R.n+2265*Eleven.lower p.plan.R (R.n+1) := by
    rw [start_next]
    norm_num [C₂,Twelve.span₀]
    omega
  change _ ≤ (start p.plan R.n:Time)+2265*(Eleven.lower p.plan.R (R.n+1):Time)
  exact_mod_cast e

#print axioms dryFar
#print axioms pastFar
#print axioms growthSpan
end
end Gacs.Paper.Frontier.Cradle.Splice
