module

public import Gacs.Paper.Uniform.LiveParityBudget
public import Gacs.Paper.Uniform.Choice

/-! §§11.6,19.1. Use a power of three for the already free
integral parameter a. The exact colony factorization ensures
both half packets have integral symbol counts at every height. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {r : ℕ}


open Twelve
namespace Height

structure Scale (g : Eleven.Layout) (r : ℕ) : Prop where
  base : g.a = 3^r
  rate : g.R = 210*g.a^5
  spare : 2*g.h ≤ g.a
  boxes : 129 ≤ g.h

def degree (s : Level) (r : ℕ) := r*(s.n+1)+3
def half (s : Level) := columns s / 2
def count (s : Level) := half s / (54*s.P)
def checks (s : Level) := Twenty.mailCount s * Live.span s / (54*s.P)
def units (s : Level) := 210^s.n * (1225 * (s.plan.a/3) * s.next.P^3)

variable (s : Level) (u : Scale s.plan r)

theorem few (s : Level) : 9 ≤ s.P :=
  s.plan.wide.trans (Eleven.divides_colony s.plan s.n).1

theorem step (s : Level) : s.next.P = s.plan.a * s.P :=
  (Eleven.pack_eq s.plan s.n).2

theorem increasing (s : Level) : s.P ≤ s.next.P := by
  rw [step]
  exact Nat.le_mul_of_pos_left _ (by have := s.plan.wide;omega)

theorem pos (s : Level) : 0 < s.P := lt_of_lt_of_le (by decide) (few s)

include u

theorem width : RS.width (degree s r) = 54*s.P := by
  have e : s.P = s.plan.a^(s.n+1) := (Eleven.pack_eq _ _).1
  rw [RS.width,degree,e,u.base,pow_add,pow_mul]; ring

theorem divides : 3*(s.plan.a/3) = s.plan.a := by
  have l := s.plan.wide
  have h := u.base
  cases r with
  | zero => norm_num at h;omega
  | succ r =>
    rw [h,pow_succ',Nat.mul_div_cancel_left _ (by decide)]

theorem exact_count : s.Q = s.next.P * (2*(units s * (54*s.P))) := by
  have next : s.next.P = s.plan.a^(s.n+2) := (Eleven.pack_eq _ _).1
  have q : s.Q = 210^(s.n+2)*s.next.P^5 := by
    rw [next,Level.Q,Eleven.Q,u.rate,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 5]
  rw [q,pow_add,units]
  calc
    _ = 210^s.n*210^2*(s.next.P^4*(s.plan.a*s.P)) := by rw [← step s,pow_succ _ 4]
    _ = _ := by
      conv => lhs;rhs;rhs;lhs;rw [← divides s u]
      ring

theorem half_exact : columns s = 2*(units s*(54*s.P)) := by
  rw [columns,exact_count s u,Nat.mul_div_cancel_left _ (pos s.next)]

theorem count_exact : count s = units s := by
  rw [count,half,half_exact s u,Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel _ (Nat.mul_pos (by decide) (pos s))]

theorem length : half s = count s*(54*s.P) := by
  rw [count_exact s u,half,half_exact s u,Nat.mul_div_cancel_left _ (by decide)]

theorem long : 8*s.P ≤ count s := by
  rw [count_exact s u,units]
  have w := s.plan.wide
  have k : 8 ≤ 1225*(s.plan.a/3) := by omega
  have f : s.P ≤ s.next.P^3 :=
    (increasing s).trans (Nat.le_self_pow (by decide) _)
  exact (Nat.mul_le_mul k f).trans (Nat.le_mul_of_pos_left _ (by positivity))

end Height


end
end Gacs.Paper.Uniform.Live.Parity

