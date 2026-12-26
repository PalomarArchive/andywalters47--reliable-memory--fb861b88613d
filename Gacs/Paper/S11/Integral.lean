module

public import Gacs.Paper.S11.Layout

/-! §§11,19. Integral bit, field-packet and track-packet
lengths in the aggregator. One constant bottom payload is
fixed before the level or the noise magnitude is chosen. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)

def initialBits := f.R * U f.R 0 * f.a^2
def pay := initialBits f * B f.R n
def portion := pay f n / P f.R n
def complement := f.h * portion f n
def cap := pay f n + complement f n
def reserveBits := cap f n / P f.R n
def packetLength := Q f.R n / P f.R (n+1)

/-- Basic positive lengths at all levels. -/
theorem lengths : 0 < f.a ∧ 0 < f.R ∧ 0 < P f.R n ∧ 0 < Q f.R n ∧ 0 < U f.R n := by
  obtain ⟨q,p⟩ := base_factors f.large n
  have := f.large
  have := f.wide
  have := (large_factors f.large n).1
  have := (large_factors f.large n).2.1
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

/-- Pₖ is at least a and the transfer of one field packet
multiplies its length by Qₖ/a, an integer. -/
theorem divides_colony : f.a ≤ P f.R n ∧ f.a^2 ∣ Q f.R n := by
  have p := (lengths f n).1
  have d : f.a^2 ∣ f.R := dvd_trans (dvd_mul_left _ _) f.aligned
  exact ⟨(pow_one f.a).symm.le.trans (Nat.pow_le_pow_right p (show 1 ≤ n+1 by omega)),
    d.trans (dvd_pow_self _ (by omega : n+2 ≠ 0))⟩

/-- Every track packet can be cut into two halves, each
of which splits into groups of 21 consecutive cells.
This uses Δ=21 in (13.4),(19.2), board #4063. -/
theorem integral_track :
    P f.R (n+1) * packetLength f n = Q f.R n ∧ 42 ∣ packetLength f n := by
  have k : 42*f.a^2 ∣ f.R := dvd_trans (Nat.mul_dvd_mul (by decide : 42 ∣ 210) dvd_rfl) f.aligned
  have d : 42*f.a ∣ f.R := dvd_trans
    (Nat.mul_dvd_mul_left 42 (dvd_pow_self _ (by decide : 2 ≠ 0))) k
  have h : 42*P f.R (n+1) ∣ Q f.R n := by
    apply dvd_trans _ (pow_dvd_pow_of_dvd d (n+2))
    rw [mul_pow]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by omega : n+2 ≠ 0)) dvd_rfl
  have p := (lengths f (n+1)).2.2.1
  obtain ⟨m,b⟩ := h
  rw [packetLength,b,mul_comm 42,mul_assoc,Nat.mul_div_cancel_left _ p]
  exact ⟨rfl,dvd_mul_right _ _⟩

/-- The denominator of the aggregate slowdown divides
the aggregate size for each level above the first. -/
theorem integral_aggregate : P f.R (n+1) ∣ B f.R (n+1) := by
  rw [B,← (integral_track f n).1]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Payload width is exactly the sum over the colony. -/
theorem aggregate : pay f (n+1) = Q f.R n * pay f n := by
  simp only [pay,B]
  ring

/-- Two factors of P divide the payload. One allows
field packets, the second permits integral relative widths
in the nonpayload fields. -/
theorem integral_pay : (P f.R n)^2 ∣ pay f n := by
  induction n with
  | zero =>
    rw [pay,initialBits,B,mul_one,(pack_eq f 0).1,pow_one]
    exact dvd_mul_left _ _
  | succ n ih =>
    rw [aggregate,(pack_eq f n).2,mul_pow]
    exact Nat.mul_dvd_mul (divides_colony f n).2 ih

/-- Field packets of equal integral width exactly
partition the payload. -/
theorem exact_portion :
    P f.R n * portion f n = pay f n ∧ P f.R n ∣ portion f n := by
  have d := integral_pay f n
  rw [sq] at d
  obtain ⟨m,t⟩ := d
  rw [portion,t,mul_assoc,Nat.mul_div_cancel_left _ (lengths f n).2.2.1]
  exact ⟨rfl,dvd_mul_right _ _⟩

/-- Pl-redun and the other full bandwidth fields can
use exactly wₖ Capₖ integer slots each. -/
theorem integral_width : P f.R n * reserveBits f n = cap f n := by
  rw [reserveBits]
  apply Nat.mul_div_cancel'
  rw [cap,complement,← (exact_portion f n).1]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right (exact_portion f n).2 _)

/-- Successive field packet widths obey the precise
ratio Qₖ/a. This is the source of room for the two
neighbor complement copies. -/
theorem portion_scale : f.a * portion f (n+1) = Q f.R n * portion f n := by
  apply Nat.eq_of_mul_eq_mul_left (lengths f n).2.2.1
  rw [← mul_assoc,mul_comm _ f.a,← (pack_eq f n).2,(exact_portion f (n+1)).1,
    aggregate,mul_left_comm,(exact_portion f n).1]

end
end Gacs.Paper.Eleven
