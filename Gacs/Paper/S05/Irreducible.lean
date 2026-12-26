module

public import Gacs.Paper.S05.BinaryOrder
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Ring

/-! Gács Example 5.15, p. 49. Irreducibility of the
specific binary trinomial for widths 2·3^s. In each
irreducible factor's quotient, the class of X has exact
multiplicative order 3^(s+1). Hence any such factor already
has degree at least 2·3^s. -/

@[expose] public section

namespace Gacs.Paper.RS
open Polynomial
noncomputable section

def modulus (s : ℕ) : (ZMod 2)[X] := X^(2 * 3^s) + (X^(3^s : ℕ) + 1)

variable (s : ℕ)

/-- The two lower terms have strictly smaller degree than
the leading monomial at every index, including s = 0. -/
theorem smaller_terms :
    (X^(3^s : ℕ) + 1 : (ZMod 2)[X]).natDegree <
      (X^(2 * 3^s : ℕ) : (ZMod 2)[X]).natDegree := by
  refine (natDegree_add_le _ _).trans_lt ?_
  rw [natDegree_X_pow,natDegree_one,natDegree_X_pow]
  have := Nat.one_le_pow s 3 (by decide)
  omega

/-- The paper's modulus is monic. -/
theorem modulus_monic : (modulus s).Monic :=
  (monic_X_pow _).add_of_left (degree_lt_degree (smaller_terms s))

/-- Its degree is exactly the advertised field width. -/
theorem modulus_degree : (modulus s).natDegree = 2 * 3^s := by
  rw [modulus,natDegree_add_eq_left_of_natDegree_lt (smaller_terms s),natDegree_X_pow]

/-- The residue of X modulo an irreducible divisor is a
primitive root of order 3^(s+1). -/
theorem root_order {g : (ZMod 2)[X]} [Fact (Irreducible g)] (div : g ∣ modulus s) :
    orderOf (AdjoinRoot.root g) = 3^(s+1) := by
  have h := AdjoinRoot.mk_eq_zero.mpr div
  rw [modulus,map_add,map_add,map_pow,map_pow,map_one,AdjoinRoot.mk_X,
    mul_comm 2,pow_mul] at h
  have two : (1 : AdjoinRoot g) + 1 = 0 := by
    simpa using congrArg (AdjoinRoot.of g) (show (1 : ZMod 2) + 1 = 0 by decide)
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply orderOf_eq_prime_pow
  · intro e
    rw [e,one_pow,two,add_zero] at h
    exact one_ne_zero h
  · rw [pow_succ,pow_mul]
    apply sub_eq_zero.mp
    calc
      _ = (AdjoinRoot.root g ^ (3^s : ℕ) - 1) *
          ((AdjoinRoot.root g ^ (3^s : ℕ))^2 + (AdjoinRoot.root g ^ (3^s : ℕ) + 1)) := by ring
      _ = 0 := by rw [h,mul_zero]

/-- The degree of any irreducible factor is a multiple
of the full width, by counting the elements in its quotient. -/
theorem factor_degree {g : (ZMod 2)[X]} (irr : Irreducible g) (div : g ∣ modulus s) :
    2 * 3^s ∣ g.natDegree := by
  let _ : Fact (Irreducible g) := ⟨irr⟩
  let B := AdjoinRoot.powerBasisAux irr.ne_zero
  let _ : Fintype (AdjoinRoot g) :=
    Fintype.ofEquiv (Fin g.natDegree → ZMod 2) B.equivFun.toEquiv.symm
  have card : Fintype.card (AdjoinRoot g) = 2^g.natDegree := by
    rw [Module.card_fintype B,ZMod.card,Fintype.card_fin]
  have ord := root_order s div
  have nz : AdjoinRoot.root g ≠ 0 := by
    intro e
    have h := pow_orderOf_eq_one (AdjoinRoot.root g)
    rw [ord,e,zero_pow (pow_ne_zero _ (by decide : (3:ℕ) ≠ 0))] at h
    exact zero_ne_one h
  have h := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ nz)
  rw [ord,card] at h
  exact binary_divides s _ h

/-- The binary polynomial x^(2·3^s) + x^(3^s) + 1 from
the constructive representation in Example 5.15 is
irreducible for every nonnegative s. -/
theorem modulus_irreducible : Irreducible (modulus s) := by
  have pos : 0 < (modulus s).natDegree := by rw [modulus_degree]; positivity
  have nz := (modulus_monic s).ne_zero
  obtain ⟨g,irr,div⟩ :=
    WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos _ pos) nz
  have le : (modulus s).natDegree ≤ g.natDegree := by
    rw [modulus_degree]
    exact Nat.le_of_dvd irr.natDegree_pos (factor_degree s irr div)
  exact (associated_of_dvd_of_natDegree_le div nz le).irreducible irr

end
end Gacs.Paper.RS
