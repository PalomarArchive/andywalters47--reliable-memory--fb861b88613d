module

public import Gacs.Paper.Time19.Child
public import Gacs.Paper.Time19.OpenStrip
public import Gacs.Paper.Time19.EarlyGuard

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y : ℤ} {t u v w : Time}

theorem reserveSpan (f : Layout) (n : ℕ) (endAt : t ≤ byFinish f n) :
    t+6*H f n ≤ endDate f n := by
  refine (add_le_add_left endAt _).trans ?_
  have le : Eleven.upper f.R n ≤ Eleven.upper f.R (n+1) := Nat.le_mul_of_pos_right _ (by
    have := large_factors f.large n;omega)
  rw [byFinish,endDate,start_next,H]
  have room : start f n + 2*Eleven.upper f.R (n+1) + 6*Eleven.upper f.R n ≤
      start f n + C₂*Eleven.upper f.R (n+1) + 3*Eleven.upper f.R (n+1) := by
    norm_num [C₂,Twelve.span₀]
    omega
  exact_mod_cast room

theorem dayGuard (a : LocalInput j.trial p.orbit j.n x j.w)
    (inside : inner p.plan j.n x y) (d : t ≤ byFinish p.plan j.n+3*j.s.high) :
    Fourteen.guard j.M j.h y t true := by
  apply Fourteen.cover
  rintro u _ h ⟨z,k,bad⟩
  obtain ⟨l,r⟩ := inside.wide z k
  have enough : t+3*j.s.high ≤ endDate p.plan j.n := by
    refine (add_le_add_left d _).trans ?_
    rw [add_assoc,show 3*j.s.high+3*j.s.high = 6*j.s.high by ring]
    exact reserveSpan _ _ le_rfl
  apply a.clean z l r u (h.trans enough) _
  · rw [← a.level.1.2,Ten.damage_iff]
    exact bad
  exact (show (endDate p.plan j.n:Time) < Ysize p.plan j.n*H p.plan j.n by
    unfold H
    exact_mod_cast paidToZero p.plan j.n).trans_le le_add_self

theorem randAt (P : Tower) (n : ℕ) (z : (P.floor n).S)
    (seen : (P.floor n).L.present z) : (P.cell n z).1 = (P.floor n).L.rand z := by
  cases n with
  | zero =>
    rcases z with ⟨a,_|_⟩
    · rfl
    exact False.elim (seen rfl)
  | succ => rfl

end
end Gacs.Paper.Frontier.Time19.Chase
