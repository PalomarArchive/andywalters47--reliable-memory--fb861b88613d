module

public import Gacs.Paper.Uniform.LiveParityEncoded
public import Gacs.Paper.Uniform.LiveBill

/-! §§11.6,19.1. Charge every pass, including all eight
check reductions and both address scans. The bound is on
three physical ages per logical pulse. A proof that the clock
presents the pulses in order is separate from this inequality. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Parity
open Strong (Word)
open RS
noncomputable section
variable {d w k n i j t u v r : ℕ}


open Twelve

theorem amount (N W : ℕ) (a : Shape) (n : a.N = N) (w : a.W = W) :
    a.duration = 44 + 104*N + 8*charge W := by
  unfold Shape.duration Shape.length Shape.loadCost Shape.checkCost
    Shape.valueCost Shape.sendCost price scans span
  rw [n,w]
  omega

theorem price_cap (W : ℕ) (h : 1 ≤ W) : charge W ≤ 198*W^4 := by
  have u : 0 < W := h
  have a : W*W ≤ W^4 := by rw [← sq]; exact Nat.pow_le_pow_right u (by decide)
  have b : W ≤ W^4 := by simpa only [pow_one] using Nat.pow_le_pow_right u (by decide : 1 ≤ 4)
  have c := Nat.pow_le_pow_right u (by decide : 3 ≤ 4)
  unfold charge work cost productCost ticks
  linarith only [a,b,c,h]

theorem budget (s : Level) (r : s.plan.R = 210*s.plan.a^5) : charge (54*s.P) ≤ s.Q := by
  have f := s.plan.wide
  have p : s.P = s.plan.a^(s.n+1) := (Eleven.pack_eq _ _).1
  have a : 0 < s.plan.a := by omega
  have large : 1 ≤ s.P := by rw [p]; exact Nat.one_le_pow _ _ a
  refine (price_cap _ (by omega)).trans ?_
  change _ ≤ s.plan.R^(s.n+2)
  rw [r,p,mul_pow,mul_pow,← pow_mul,← pow_mul]
  have v : 198*54^4 ≤ 210^(s.n+2)*s.plan.a^6 :=
    (show 198*54^4 ≤ (210:ℕ)^2*9^6 by decide).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left f _))
  calc
    _ = (198*54^4)*s.plan.a^((s.n+1)*4) := by rw [Nat.mul_assoc]
    _ ≤ (210^(s.n+2)*s.plan.a^6)*s.plan.a^((s.n+1)*4) :=
      Nat.mul_le_mul_right _ v
    _ ≤ _ := by
      rw [Nat.mul_assoc,← pow_add]
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right a (by omega)

theorem fits_age (s : Level) (r : s.plan.R = 210*s.plan.a^5)
    (m : Visit) (e : m.s = s) (slack : 300 ≤ m.setup) (a : Shape)
    (n : a.N = s.Q) (w : a.W = 54*s.P) :
    3*a.duration + s.Q ≤ m.code := by
  have h := (stages s).1
  have b := budget s r
  rw [amount _ _ a n w,Visit.code,e]
  have t := Nat.mul_le_mul_right s.Q slack
  rw [Nat.add_mul]
  omega


end
end Gacs.Paper.Uniform.Live.Parity

