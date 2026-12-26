module

public import Gacs.Paper.S11.Redundancy

/-! Sufficiency for the static bit counts on pp.179–181.
A coding and transfer algorithm, with its costs, remains
necessary in §§18–19. -/

@[expose] public section

namespace Gacs.Paper.Eleven

open MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable (f : Layout) (n : ℕ)

/-- Four check symbols, each containing Δ = 21 payload
fields, fit in the opposite half of Pl-redun of a packet. -/
theorem parity_room :
    4 * (21 * pay f n) ≤ packetLength f n / 2 * reserveBits f n := by
  have s : P f.R n ≤ P f.R (n+1) := by
    rw [(pack_eq f n).2]
    exact Nat.le_mul_of_pos_left _ (lengths f n).1
  have r : 84 ≤ f.R := by
    have d := Nat.le_of_dvd (lengths f n).2.1 f.aligned
    have a := Nat.pow_le_pow_left f.wide 2
    omega
  have big := Nat.mul_le_mul_right (P f.R n + P f.R (n+1)) r
  have h : 84 * P f.R n ≤ packetLength f n / 2 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr (by have := packet1115 f n; omega)
  rw [← (exact_portion f n).1]
  convert Nat.mul_le_mul h (reserved f n).1 using 1
  ring

/-- A full encoded track packet, including all its
Pl-redun slots, fits into the corresponding Payload-to-nb
field over the whole colony. -/
theorem display_room :
    packetLength f n * (pay f n + reserveBits f n) ≤ Q f.R n * reserveBits f n := by
  have size : P f.R n + 1 ≤ P f.R (n+1) := by
    rw [(pack_eq f n).2]
    have := Nat.mul_le_mul_right (P f.R n) f.wide
    have := (lengths f n).2.2.1
    omega
  have h : pay f n + reserveBits f n ≤ P f.R (n+1)*reserveBits f n := by
    apply le_trans _ (Nat.mul_le_mul_right _ size)
    rw [Nat.succ_mul,← (exact_portion f n).1]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (reserved f n).1) _
  rw [← (integral_track f n).1,mul_comm (P f.R (n+1)),mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- The Util track can accommodate the entire upper
complement plus eight 21-cell check symbols of the same
width. Two groups of four also fit if checks are split. -/
theorem complement_room (slots : 2*f.h ≤ f.a) :
    complement f (n+1) + 8 * (21 * reserveBits f n) ≤ Q f.R n * reserveBits f n := by
  have t : 336 ≤ Q f.R n := by
    have := Nat.pow_le_pow_left f.large 2
    exact (by decide : 336 ≤ 23^2).trans (this.trans
      (Nat.pow_le_pow_right (lengths f n).2.1 (by omega : 2 ≤ n+2)))
  have c := util_room f n slots
  have := Nat.mul_le_mul_right (reserveBits f n) t
  omega

/-- Explicit shape of the simultaneous storage bound.
Any fixed finite number m of full bandwidth fields and
any fixed K fit after choosing the parameters. This says
nothing about program length or the number of fields used. -/
theorem simultaneous (m K M : ℕ) (mk : 0 < K) :
    ∃ f : Layout, f.K = K ∧ M ≤ f.R ∧ 2*f.h ≤ f.a ∧
      ∀ n, m * reserveBits f n ≤ complement f n ∧
        complement f (n+1) + 8 * (21 * reserveBits f n) ≤ Q f.R n * reserveBits f n ∧
        4 * (21 * pay f n) ≤ packetLength f n / 2 * reserveBits f n ∧
        packetLength f n * (pay f n + reserveBits f n) ≤ Q f.R n * reserveBits f n := by
  obtain ⟨g,a,k,h,r⟩ := choose_layout (9+4*m) K (2*m+1) M (by omega) mk (by omega) (by omega)
  have enough : 2*g.h ≤ g.a := by omega
  exact ⟨g,k,r,enough,fun i =>
    ⟨allocate g i (by omega),complement_room g i enough,parity_room g i,display_room g i⟩⟩

end
end Gacs.Paper.Eleven
