module

public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.Tactic.NormNum

/-! Gács Example 5.15, p. 49. Arithmetic of the binary
field sizes. If 3^(s+1) divides 2^m−1, then 2·3^s
divides m. No enumeration of field sizes is needed. -/

@[expose] public section

namespace Gacs.Paper.RS

/-- The multiplicative order of 2 modulo 3^(s+1) is
exactly 2·3^s. Squaring leaves the element 1+3 of order
3^s, and reduction modulo 3 forces even order. -/
theorem binary_order (s : ℕ) :
    orderOf (2 : ZMod (3^(s+1))) = 2 * 3^s := by
  have sq : orderOf ((2 : ZMod (3^(s+1)))^2) = 3^s := by
    rw [show (2 : ZMod (3^(s+1)))^2 = 1 + (3 : ℕ) by norm_num]
    exact ZMod.orderOf_one_add_prime Nat.prime_three (by decide) s
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul,← sq]
    exact pow_orderOf_eq_one _
  apply ((show Nat.Coprime 2 3 by decide).pow_right s).mul_dvd_of_dvd_of_dvd
  · let π := ZMod.castHom (show 3 ∣ 3^(s+1) from dvd_pow_self _ (Nat.succ_ne_zero _)) (ZMod 3)
    have h := orderOf_map_dvd π.toMonoidHom (2 : ZMod (3^(s+1)))
    have ord : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [RingHom.toMonoidHom_eq_coe] at h
    simpa only [MonoidHom.coe_ofClass,map_ofNat,ord] using h
  · rw [← sq]
    exact orderOf_pow_dvd 2

/-- A field of size 2^m with an element of order 3^(s+1)
must have degree divisible by 2·3^s. -/
theorem binary_divides (s m : ℕ) (h : 3^(s+1) ∣ 2^m - 1) : 2 * 3^s ∣ m := by
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_sub (Nat.one_le_pow m 2 (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    sub_eq_zero] at z
  rw [← binary_order]
  exact orderOf_dvd_of_pow_eq_one z

end Gacs.Paper.RS
