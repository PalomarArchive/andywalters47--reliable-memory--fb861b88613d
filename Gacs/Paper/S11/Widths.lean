module

public import Gacs.Paper.S11.Integral

/-! Levelwise capacity bounds of Lemma 11.6. The choice
of bottom payload is intentionally generous. It allows
an elementary check that the entire binary representation
of U′ fits even in one payload field packet. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)

/-- The number of cells in every packet is at least
R times the sum of the two packet counts. -/
theorem packet1115 :
    f.R * (P f.R n + P f.R (n+1)) ≤ packetLength f n := by
  exact (Nat.le_div_iff_mul_le (lengths f (n+1)).2.2.1).mpr (packet_space f n)

/-- The nominal period including all of (12.2)–(12.3)
grows by at most aR at the next level. -/
theorem period_growth :
    U f.R (n+1) ≤ f.a * f.R * U f.R n := by
  have h : 13 ≤ f.a * 13 := Nat.le_mul_of_pos_left _ (lengths f n).1
  rw [charge,charge,(pack_eq f (n+1)).2,
    show Q f.R (n+1) = f.R*Q f.R n from pow_succ' _ _]
  convert Nat.mul_le_mul_right (132*(f.R*Q f.R n))
    (Nat.add_le_add_left h ((2*f.K+1)*f.R*(f.a*P f.R (n+1)))) using 1 <;> ring

/-- The packet length can pay for the full scheduled
period as an integer even before taking a logarithm. -/
theorem length_paid : f.R * U f.R n ≤ portion f n := by
  induction n with
  | zero =>
    rw [portion,pay,B,mul_one,initialBits,(pack_eq f 0).1,pow_one]
    exact (Nat.le_div_iff_mul_le (lengths f 0).1).mpr
      (Nat.mul_le_mul_left _ ((pow_one f.a).symm.le.trans
        (Nat.pow_le_pow_right (lengths f 0).1 (by decide : 1 ≤ 2))))
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (lengths f n).1
    rw [portion_scale]
    have a : f.a^2 ≤ f.R := Nat.le_of_dvd (lengths f n).2.1
      (dvd_trans (dvd_mul_left _ _) f.aligned)
    have b : f.a^2*f.R ≤ Q f.R n := by
      rw [Q]
      exact (Nat.mul_le_mul_right _ a).trans ((sq _).ge.trans
        (Nat.pow_le_pow_right (lengths f n).2.1 (by omega : 2 ≤ n+2)))
    calc
      _ ≤ f.a * (f.R * (f.a*f.R*U f.R n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (period_growth f n))
      _ = f.a^2*f.R * (f.R * U f.R n) := by ring
      _ ≤ _ := Nat.mul_le_mul b ih

/-- In particular the payload packet is positive. -/
theorem portion_pos : 0 < portion f n :=
  lt_of_lt_of_le (Nat.mul_pos (lengths f n).2.1 (lengths f n).2.2.2.2) (length_paid f n)

/-- The complement fields have exactly h payload
packets of space, while one bandwidth-width field costs
at most two such packets. -/
theorem reserved :
    portion f n ≤ reserveBits f n ∧ reserveBits f n ≤ 2 * portion f n := by
  have p := (lengths f n).2.2.1
  have h : f.h ≤ P f.R n := f.narrow.trans (divides_colony f n).1
  have k : cap f n = P f.R n*portion f n + f.h*portion f n := by
    rw [(exact_portion f n).1]; rfl
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [integral_width,k]
    exact Nat.le_add_right _ _
  · apply Nat.le_of_mul_le_mul_left _ p
    rw [integral_width,k]
    linarith [Nat.mul_le_mul_right (portion f n) h]

/-- (11.11) and (11.13), with the entire binary length
including the leading digit and exact integral bandwidth. -/
theorem storage :
    f.R * (Nine.digits (U f.R n)).length ≤ reserveBits f n ∧
    reserveBits f n ≤ cap f n := by
  have p := (lengths f n).2.2.2.2
  have l : (Nine.digits (U f.R n)).length ≤ U f.R n := by
    rw [digits_length]
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le p.ne')
  refine ⟨(Nat.mul_le_mul_left _ l).trans ((length_paid f n).trans (reserved f n).1),?_⟩
  exact (Nat.le_mul_of_pos_left _ (lengths f n).2.2.1).trans_eq (integral_width f n)

/-- (11.14) with room for both directions of transfer. -/
theorem transfer :
    reserveBits f (n+1) < Q f.R n * reserveBits f n := by
  apply lt_of_le_of_lt (reserved f (n+1)).2
  calc
    _ < f.a * portion f (n+1) := Nat.mul_lt_mul_of_pos_right
      ((by decide : 2 < 9).trans_le f.wide) (portion_pos f (n+1))
    _ = Q f.R n * portion f n := portion_scale f n
    _ ≤ _ := Nat.mul_le_mul_left _ (reserved f n).1

end
end Gacs.Paper.Eleven
