module

public import Gacs.Paper.Time19.BirthGoal
public import Gacs.Paper.Time19.Region

/-! LocalInput's actual restoration payment covers the entire
history back to zero, including the guard for the first switch. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

variable (f : Layout) (n : ℕ)

theorem paidToZero :
    endDate f n < Ysize f n * Eleven.upper f.R n := by
  have large : 529 ≤ hiFactor f.R n := by
    rw [(period_factors f.large n).2]
    exact le_trans (Nat.mul_le_mul f.large (f.large.trans (base_factors f.large n).1)) le_add_self
  have upper : 529 * Eleven.upper f.R n ≤ Eleven.upper f.R (n+1) := by
    rw [mul_comm 529]
    exact Nat.mul_le_mul_left _ large
  have g : Ysize f n * Eleven.upper f.R n =
      (C₂+(Twelve.span₀+2+6)+3)*Eleven.upper f.R (n+1) := by
    rw [Ysize,show Eleven.upper f.R (n+1) = Eleven.upper f.R n * hiFactor f.R n from rfl]
    ring
  rw [g,endDate,start_next]
  have r := (rise_bounds f n).2
  have z := (scales_pos f.large n).2.2
  norm_num [start,C₂,Twelve.span₀]
  omega

theorem beforeOpen : (start f n:Time) + H f n ≤ openAt f n 0 := by
  have r : Eleven.upper f.R n ≤ Eleven.upper f.R (n+1) := Nat.le_mul_of_pos_right _ (by
    have := large_factors f.large n;omega)
  rw [openAt,Nat.cast_zero,zero_mul,add_zero]
  exact add_le_add_right (Nat.cast_le.mpr r) _

theorem earlyZone {t : Time} (d : t ≤ openAt f n 0) :
    t+3*H f n ≤ endDate f n := by
  have le : Eleven.upper f.R n ≤ Eleven.upper f.R (n+1) := Nat.le_mul_of_pos_right _ (by
    have := large_factors f.large n;omega)
  refine (add_le_add d (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le) (by norm_num : (0:Time) ≤ 3))).trans ?_
  rw [openAt,Nat.cast_zero,zero_mul,add_zero,endDate,start_next]
  have c : start f n + Eleven.upper f.R (n+1) ≤ start f n + C₂*Eleven.upper f.R (n+1) := by
    norm_num [C₂,Twelve.span₀]
    omega
  exact_mod_cast Nat.add_le_add_right c (3*Eleven.upper f.R (n+1))

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t : Time}

theorem earlyGuard (a : LocalInput j.trial p.orbit j.n x j.w)
    (inside : inner p.plan j.n x y) (d : t ≤ openAt p.plan j.n 0) :
    Fourteen.guard j.M j.h y t true := by
  apply Fourteen.cover
  rintro u _ h ⟨z,k,bad⟩
  obtain ⟨l,r⟩ := inside.wide z k
  apply a.clean z l r u (h.trans (earlyZone _ _ d)) _
  · rw [← a.level.1.2,Ten.damage_iff]
    exact bad
  exact (show (endDate p.plan j.n:Time) < Ysize p.plan j.n*H p.plan j.n by
    unfold H
    exact_mod_cast paidToZero p.plan j.n).trans_le le_add_self

end
end Gacs.Paper.Frontier.Time19.Chase
