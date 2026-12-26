module

public import Gacs.Paper.S05.BinaryCode

/-! §19.1 and Example 5.15. Interpret finite coefficient rows in the exact field of the decoder. All additions on the wire are bitwise exclusive or. -/

@[expose] public section

namespace Gacs.Paper.RS.Wire
open Gacs.Strong (Word)
open Polynomial
variable {d : ℕ}

abbrev Row (d : ℕ) := Word (width d)
def blank (d : ℕ) : Row d := fun _ => false
def mark (d k : ℕ) : Row d := fun i => decide (i.val = k)
def plus (a b : Row d) : Row d := fun i => xor (a i) (b i)
def mask (v : Bool) (a : Row d) : Row d := fun i => v && a i

noncomputable section

def Xd (d : ℕ) := AdjoinRoot.root (modulus d)
def value (a : Row d) := (bits d).symm a
def poly (a : Row d) := ∑ i : Fin (width d), C (bitEquiv (a i)) * X^i.val
def digit (d : ℕ) (a : Bool) : BinaryField d := if a then 1 else 0

theorem size (d : ℕ) : 2 ≤ width d := by
  have h := Nat.one_le_pow d 3 (by decide)
  unfold width
  omega

theorem value_eq (a : Row d) : value a = AdjoinRoot.mk (modulus d) (poly a) := by
  have small : (poly a).natDegree ≤ width d - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow _).le.trans (by omega))
  have keep : poly a %ₘ modulus d = poly a := by
    apply (modByMonic_eq_self_iff (modulus_monic d)).mpr
    apply degree_lt_degree
    rw [modulus_degree]
    change _ < width d
    have := size d
    omega
  apply (bits d).injective
  rw [value,Equiv.apply_symm_apply]
  funext j
  apply bitEquiv.injective
  rw [remainder_bit,keep,poly,finsetSum_coeff]
  simp [coeff_C_mul,coeff_X_pow,Fin.val_inj]

theorem digit_eq (a : Bool) : AdjoinRoot.of (modulus d) (bitEquiv a) = digit d a := by
  cases a <;> simp [bitEquiv,digit]

theorem evaluate (a : Row d) :
    value a = ∑ i : Fin (width d), digit d (a i) * (Xd d)^i.val := by
  rw [value_eq]
  simp only [poly,map_sum,map_mul,AdjoinRoot.mk_C,digit_eq,map_pow,AdjoinRoot.mk_X,Xd]

theorem value_blank (d : ℕ) : value (blank d) = 0 := by
  rw [evaluate];simp [blank,digit]

theorem value_mark {k : ℕ} (h : k < width d) : value (mark d k) = Xd d ^ k := by
  rw [evaluate,Finset.sum_eq_single (⟨k,h⟩ : Fin (width d))]
  · simp [mark,digit]
  · intro i _ ne
    have e : i.val ≠ k := fun bad => ne (Fin.ext bad)
    simp [mark,e,digit]
  · simp

theorem char_two (d : ℕ) : (1 : BinaryField d) + 1 = 0 := by
  simpa using congrArg (AdjoinRoot.of (modulus d)) (show (1 : ZMod 2) + 1 = 0 by decide)

theorem digit_add (d : ℕ) (a b : Bool) : digit d (xor a b) = digit d a + digit d b := by
  cases a <;> cases b <;> simp [digit,char_two]

theorem digit_mul (d : ℕ) (a b : Bool) : digit d (a && b) = digit d a * digit d b := by
  cases a <;> cases b <;> simp [digit]

theorem value_plus (a b : Row d) : value (plus a b) = value a + value b := by
  simp only [evaluate,plus,digit_add,add_mul,Finset.sum_add_distrib]

theorem value_mask (u : Bool) (a : Row d) : value (mask u a) = digit d u * value a := by
  simp only [evaluate,mask,digit_mul,mul_assoc,Finset.mul_sum]

theorem self_add (a : BinaryField d) : a + a = 0 := by
  rw [show a+a = (1+1)*a by ring,char_two,zero_mul]

end

end Gacs.Paper.RS.Wire
