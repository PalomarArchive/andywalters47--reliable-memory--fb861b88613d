module

public import Gacs.Paper.Uniform.LiveParityFit

/-! §19.5 on the installed 128 mailboxes. The padded carrier through the eighth check occupies at most 2Q/11. The per-symbol bit-arithmetic charge fits at least one hundred million times even on the lowest floor. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Recover
open Gacs.Strong (Word)
open Twelve RS
noncomputable section
open scoped Classical
set_option synthInstance.maxSize 1024

open Parity Parity.Height
variable {r : ℕ} (s : Level) (ok : Scale s.plan r)

def carrierWidth (s : Level) := (checks s + 8) * (54*s.P)

include ok

theorem floorSize : 729 ≤ s.plan.a := by
  have h := ok.spare
  have v := ok.boxes
  have k : 258 ≤ 3^r := ok.base ▸ (by omega : 258 ≤ s.plan.a)
  have d : 6 ≤ r := by
    by_contra! e
    have l := Nat.pow_le_pow_right (by decide : 0 < 3) (show r ≤ 5 by omega)
    omega
  rw [ok.base]
  exact Nat.pow_le_pow_right (by decide : 0 < 3) d

theorem packed (installed : s.plan.h = 129) : 11 * carrierWidth s ≤ 2*s.Q := by
  have m : 8*(54*s.P) ≤ Live.span s := by
    have c := long s ok
    have y := Height.few s
    have b := Nat.mul_le_mul_right (54*s.P) (show 8 ≤ count s by omega)
    rw [← length s ok] at b
    apply b.trans
    rw [Live.span,twice s ok]
    exact (show half s ≤ 2*half s by omega).trans (Nat.le_mul_of_pos_left _ (pos s))
  have p := (Nat.mul_le_mul_right (Live.span s) (floorSize s ok)).trans_eq (Height.extent s)
  rw [carrierWidth,Nat.add_mul,← even s ok,Twenty.mailCount,installed]
  omega

theorem plenty : 100000000 * Parity.charge (54*s.P) ≤ s.Q := by
  have f := floorSize s ok
  have p : s.P = s.plan.a^(s.n+1) := (Eleven.pack_eq _ _).1
  have a : 0 < s.plan.a := by omega
  have h := pos s
  refine (Nat.mul_le_mul_left _ (price_cap _ (by omega : 1 ≤ 54*s.P))).trans ?_
  change _ ≤ s.plan.R^(s.n+2)
  rw [ok.rate,p,mul_pow,mul_pow,← pow_mul,← pow_mul]
  have v : 100000000*(198*54^4) ≤ 210^(s.n+2)*s.plan.a^6 :=
    (show 100000000*(198*54^4) ≤ (210:ℕ)^2*729^6 by decide).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left f _))
  calc
    _ = (100000000*(198*54^4))*s.plan.a^((s.n+1)*4) := by simp only [Nat.mul_assoc]
    _ ≤ (210^(s.n+2)*s.plan.a^6)*s.plan.a^((s.n+1)*4) :=
      Nat.mul_le_mul_right _ v
    _ ≤ _ := by
      rw [Nat.mul_assoc,← pow_add]
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right a (by omega)

end
end Gacs.Paper.Uniform.Live.Recover

