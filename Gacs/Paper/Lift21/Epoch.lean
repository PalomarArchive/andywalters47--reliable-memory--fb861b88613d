module

public import Gacs.Paper.S11.Charged
public import Gacs.Paper.Lift21.Contact

/-! C ← D via 21.7. Make the finite number of upper dwell periods and every size comparison in 21.12 explicit. The local growth and ancestry bounds come from D. -/

@[expose] public section

namespace Gacs.Paper.Lift21

open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)

set_option exponentiation.threshold 6000
set_option maxRecDepth 2100

def epochs := 2934
def wideEnough := (2 ^ epochs * (7*C₁)) * 3 + 1
def spent (k : ℕ) (t : Time) :=
  (start f n:Time) + (k:Time)*lower f.R (n+1) ≤ t

/-- Between the two fixed observation dates there is time for
at most 2934 full lower dwells of the next level. -/
theorem spent_le {k : ℕ} {t : Time} (h : spent f n k t)
    (l : t ≤ start f (n+1)) : k ≤ epochs := by
  have d := h.trans l
  rw [start_next,Nat.cast_add,Nat.cast_mul] at d
  have a : k * lower f.R (n+1) ≤ C₂ * upper f.R (n+1) := by
    exact_mod_cast (le_of_add_le_add_left d)
  have r : 402 * upper f.R (n+1) ≤ 403 * lower f.R (n+1) := f.lock_cost (n+1)
  apply Nat.le_of_mul_le_mul_right _ (scales_pos f.large (n+1)).2.1
  norm_num [epochs,C₂,Twelve.span₀] at *
  omega

/-- Repeated doubling of an exceptional initial run satisfies
the geometric bound for every intermediate epoch. -/
theorem doubling (width : ℕ → ℤ) (h : width 0 ≤ 7 * span f n) (k : ℕ)
    (d : ∀ j < k, width (j+1) ≤ 2 * width j) :
    width k ≤ 2^k * (7 * span f n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (d k k.lt_succ_self).trans (mul_le_mul_of_nonneg_left
      (ih fun j l => d j (l.trans k.lt_succ_self)) (by norm_num))

set_option exponentiation.threshold 6000 in
/-- A single finite lower bound on R keeps every exceptional
run under a third of a body, including the last possible doubling.
The initial 7 C₁ B bound is essential to this calculation. -/
theorem still_thin (wide : wideEnough ≤ f.R) (width : ℕ → ℤ)
    (h : width 0 ≤ 7 * span f n) {k : ℕ} (g : k ≤ epochs)
    (d : ∀ j < k, width (j+1) ≤ 2 * width j) :
    3 * width k < big f n := by
  have p : 0 ≤ 7 * span f n := by unfold span; positivity
  have u := (doubling f n width h k d).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) g) p)
  have e : 2^epochs * (7*C₁) * 3 < Q f.R n :=
    Nat.lt_of_succ_le (wide.trans (base_factors f.large n).1)
  have a : (2:ℤ)^epochs * (7*C₁) * 3 * B f.R n < big f n := by
    unfold big
    rw [show B f.R (n+1) = B f.R n * Q f.R n from rfl,mul_comm (B f.R n)]
    exact_mod_cast Nat.mul_lt_mul_of_pos_right e (scales_pos f.large n).1
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℤ) ≤ 3)) ?_
  convert a using 1
  unfold span
  ring

/-- A trace entering K' from its exterior and traveling one upper
width per elapsed dwell, with two widths of endpoint slack, cannot
reach any cell intersecting K. -/
theorem distant {x z y : ℤ} {k : ℕ} (g : k ≤ epochs)
    (s : x - big f n < z ∧ z < x + 2*big f n)
    (u : y < left f n x ∨ right f n x ≤ y) :
    ((k:ℤ)+2)*big f n < |z-y| := by
  have p : 0 < big f n := by exact_mod_cast (scales_pos f.large (n+1)).1
  have c : (k:ℤ) ≤ epochs := by exact_mod_cast g
  have e := mul_le_mul_of_nonneg_right c p.le
  change y < x-guard*big f n ∨ x+(guard+2:ℤ)*big f n ≤ y at u
  norm_num [epochs,guard,C₂,Twelve.span₀] at e u
  rw [lt_abs,add_mul]
  omega

/-- Even Q*, a lower bound on the upper work needed to mature,
exceeds the total number of elapsed dwells. -/
theorem young (hf : Ready f) : epochs < Q f.R (n+1) :=
  lt_of_lt_of_le (by decide : epochs < 2*SelfOrg.cost)
    (hf.large.trans (base_factors f.large (n+1)).1)

end
end Gacs.Paper.Lift21
