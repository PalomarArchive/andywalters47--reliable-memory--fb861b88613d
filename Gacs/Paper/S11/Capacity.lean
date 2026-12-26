module

public import Gacs.Paper.S11.Frame
public import Gacs.Paper.S05.Proposition517

/-! Lemma 11.6 and the simultaneous representation of
payload complements in §19.1–3, pp.179–181,186–187.
These are conditional width obstructions (#4054). -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

open Gacs.Strong (Word)

/-- The bandwidth condition (11.15) fails already at
level one under all three printed choices in (11.9). -/
theorem packet_first {R : ℕ} (r : 0 < R) :
    ¬ (1/((R:ℝ)*2^2)) * Q R 0 ≥ R*((R:ℝ)*1^2+(R:ℝ)*2^2) := by
  have p : (0:ℝ) < R := by exact_mod_cast r
  unfold Q
  push_cast
  norm_num
  field_simp
  have m : (1:ℝ) ≤ R := by exact_mod_cast r
  linarith

/-- A lossless Util encoding of all c′ complement bits
needs at least c′ slots over the entire colony. -/
theorem util_slots {q u c' : ℕ} (encode : Word c' → Fin q → Word u)
    (inj : Function.Injective encode) : c' ≤ q*u := by
  have h := Fintype.card_le_of_injective _ inj
  rw [capacity,Fintype.card_fun,capacity,Fintype.card_fin,← pow_mul,mul_comm] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

/-- Separate full slots for Util, Retrieved₋ and
Retrieved₊ force a factor of three in the payload
complement budget. -/
theorem retrieved_slots {q u c c' : ℕ} (encode : Word c' → Fin q → Word u)
    (inj : Function.Injective encode)
    (slots : Fin 3 × Fin u ↪ Fin c) : 3*c' ≤ q*c := by
  have t := Fintype.card_le_of_injective _ slots.injective
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at t
  rw [← mul_comm c q]
  calc
    _ ≤ 3*(q*u) := Nat.mul_le_mul_left _ (util_slots encode inj)
    _ = 3*u*q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ t

/-- An explicit growth comparison, with a four-level
offset to avoid any asymptotic assumption. -/
theorem geometric_width (m : ℕ) : 2^m * (m+5)^2 ≤ 3^(m+4) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ,show m+1+4 = m+4+1 by omega,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 3 ih)
    rw [mul_assoc,mul_assoc]
    apply Nat.mul_le_mul_left
    nlinarith

/-- At all heights a positive aggregated payload and
Pl-redun of relative width 1/(Rk²) are incompatible with
the two simultaneous full-width Retrieved slots. This
allows an arbitrary positive body sequence obeying the
colony recursion and arbitrary positive colony sizes. -/
theorem packet_obstruction (R d : ℕ) (dp : 0 < d)
    (q b c u : ℕ → ℕ) (init : b 0 = 1) (pos : ∀ n, 0 < b n)
    (body : ∀ n, b (n+1) = b n * q n)
    (encode : ∀ n, Word (c (n+1)) → Fin (q n) → Word (u n))
    (inj : ∀ n, Function.Injective (encode n))
    (slots : ∀ n, Fin 3 × Fin (u n) ↪ Fin (c n))
    (check : ∀ n, b n * d ≤ R*(n+1)^2*c n) : False := by
  have shrink (n) : 3^n * c n ≤ b n * c 0 := by
    induction n with
    | zero => simp [init]
    | succ n ih =>
      rw [pow_succ,mul_assoc,body]
      calc
        _ ≤ 3^n * (q n*c n) :=
          Nat.mul_le_mul_left _ (retrieved_slots (encode n) (inj n) (slots n))
        _ = 3^n * c n * q n := by ring
        _ ≤ b n * c 0 * q n := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  have squeeze (n) : 3^n ≤ R*c 0*(n+1)^2 := by
    apply Nat.le_of_mul_le_mul_right _ (pos n)
    calc
      _ ≤ 3^n * (b n*d) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ dp)
      _ ≤ 3^n * (R*(n+1)^2*c n) := Nat.mul_le_mul_left _ (check n)
      _ = R*(n+1)^2 * (3^n*c n) := by ring
      _ ≤ R*(n+1)^2 * (b n*c 0) := Nat.mul_le_mul_left _ (shrink n)
      _ = _ := by ring
  let m := R*c 0
  have h : 2^m * (m+5)^2 ≤ m*(m+5)^2 := (geometric_width m).trans (squeeze (m+4))
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_right h (by positivity))) Nat.lt_two_pow_self

end
end Gacs.Paper.Eleven
