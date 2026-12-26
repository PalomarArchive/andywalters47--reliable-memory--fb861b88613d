module

public import Gacs.Paper.S14.Elapsed

/-! How much of the p.135 computation part pays
for communication over the actual history. Count
age changes on a single site. -/

@[expose] public section

namespace Gacs.Paper.Fourteen

open MeasureTheory Twelve Thirteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {a : Reading s S D}
    (k : Computing a) (i : ℤ) (c : S → Counter p₁)

include k

/-- At a site with the March projection, an age
increase by N+1 within the interval pays for four
upper periods for each of N sites. No common age
or timer phase across the sites is needed. -/
theorem enough_time (l : i ∈ block a) (m : onlyMarch a i c)
    (ratio : 2*a.M.P.upper ≤ 3*a.M.P.lower)
    {t : Time} (r : t ∈ era a) (n : ℕ)
    (age : (output a i a.start).age.val + n + 1 ≤ (output a i t).age.val) :
    a.start + 4*n*a.M.P.upper ≤ t := by
  have e := elapsed k i c l m r
  have b : 6*n+(meterAt a i c a.start+1) ≤ meterAt a i c t := by
    have u := (age_range (output a i a.start).toCell (c (a.h (site a i) a.start))).2
    have v := (age_range (output a i t).toCell (c (a.h (site a i) t))).1
    change meterAt a i c a.start < p₁*(output a i a.start).age.val+p₁ at u
    change p₁*(output a i t).age.val ≤ meterAt a i c t at v
    rw [show p₁ = 132 by decide] at u v
    omega
  have u : 4*n*a.M.P.upper ≤ 6*n*a.M.P.lower :=
    calc
      _ = (2*n:Time)*(2*a.M.P.upper) := by ring
      _ ≤ (2*n:Time)*(3*a.M.P.lower) := mul_le_mul_of_nonneg_left ratio zero_le
      _ = _ := by ring
  have g := mul_le_mul_of_nonneg_right
    (show 6*n+((meterAt a i c a.start:Time)+1) ≤ (meterAt a i c t:Time) by exact_mod_cast b)
    (show 0 ≤ a.M.P.lower from zero_le)
  rw [add_mul] at g
  have p := (add_le_add_left u (((meterAt a i c a.start:Time)+1)*a.M.P.lower)).trans g
  apply le_of_add_le_add_right
  exact (show a.start+4*n*a.M.P.upper+
      ((meterAt a i c a.start:Time)+1)*a.M.P.lower ≤ _ from by
    rw [add_assoc]
    exact add_le_add_right p a.start).trans e

/-- If the former size was L and the current count
is at most 2L, even a half computation interval
of floor(RL/20) age advances is more than enough
for the two passes. The needed intact interval and
the chosen center premise remain explicit. -/
theorem half_computation (c' : chosen a) (l : i ∈ block a) (m : onlyMarch a i c)
    (ratio : 2*a.M.P.upper ≤ 3*a.M.P.lower)
    {t : Time} (r : t ∈ era a) (n : GSize s)
    (small : (report a.e).val ≤ 2*n.val)
    (age : (output a i a.start).age.val + s.plan.R*n.val/20 ≤ (output a i t).age.val) :
    ∀ j ∈ block a, agreeAt a j t ∧ (output a j t).ends = a.e ∧
      ((report (output a j t).ends).val:ℤ) = population a.e := by
  have z := (reported a.e k.cover).2
  have q : 210 ≤ s.plan.R := Nat.le_of_dvd (by have := s.plan.large; omega)
    (dvd_trans (dvd_mul_right _ _) s.plan.aligned)
  have p := Nat.mul_le_mul_right n.val q
  have e := enough_time k i c l m ratio r (report a.e).val (by omega)
  exact fun j h => agreement k c' h e r.2

end
end Gacs.Paper.Fourteen
