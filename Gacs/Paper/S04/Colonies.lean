module

public import Gacs.Paper.S03.Alphabet

/-! Gács, math/0003117v2, §§4.1–4.2, pp. 25–27. A colony
is a finite string of successive cell bases. Unit spacing gives
Definition 4.1. The same notation handles body size B on p. 31.
Addresses are ordinary binary fields, least significant bit first. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word Field read)
noncomputable section

def seat {Q : ℕ} (x : ℤ) (B : ℕ) (i : Fin Q) : ℤ := x + i.val*B
def colony (x : ℤ) (Q : ℕ) := Set.range (seat (Q := Q) x 1)
def period (start U : ℕ) := Set.Ico start (start+U)

variable {q d Q B : ℕ} {x y : ℤ}

/-- The unit colony consists precisely of the Q sites in
the integer interval starting at its base. -/
theorem colony_eq : colony x Q = Set.Ico x (x+Q) := by
  ext y
  constructor
  · rintro ⟨i,rfl⟩
    simp only [Set.mem_Ico,seat,Nat.cast_one,mul_one]
    omega
  · rintro ⟨l,r⟩
    refine ⟨⟨(y-x).toNat,by omega⟩,?_⟩
    simp only [seat,Nat.cast_one,mul_one]
    omega

/-- No two distinct colony addresses denote the same site. -/
theorem seat_injective (pos : 0 < B) : Function.Injective (seat (Q := Q) x B) := by
  intro i j eq
  have b : (B : ℤ) ≠ 0 := by omega
  have h : (i.val:ℤ) = j.val := mul_right_cancel₀ b (add_left_cancel eq)
  exact Fin.ext (by omega)

/-- The seat at address i lies in the colony's length-QB body. -/
theorem seat_inside (x : ℤ) (i : Fin Q) (pos : 0 < B) :
    x ≤ seat x B i ∧ seat x B i < x + (Q*B:ℕ) := by
  have u := Nat.mul_lt_mul_of_pos_right i.isLt pos
  unfold seat
  rw [← Nat.cast_mul]
  omega

def binary (d n : ℕ) : Word d := fun i => n.testBit i.val

/-- Sufficiently wide binary fields distinguish every allowed
address. -/
theorem binary_inj (wide : Q ≤ 2^d) :
    Function.Injective (fun a : Fin Q => binary d a.val) := by
  intro a b eq
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < d
  · exact congrFun eq ⟨i,lt⟩
  have h : Q ≤ 2^i := wide.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_lt_two_pow (a.isLt.trans_le h),Nat.testBit_lt_two_pow (b.isLt.trans_le h)]

structure Addr (q d Q : ℕ) where
  field : Field q d
  wide : Q ≤ 2^d

def atAddress (A : Addr q d Q) (s : Word q) (i : Fin Q) :=
  read A.field s = binary d i.val

/-- A state's address field can give at most one valid index.
Malformed bit strings need not provide a valid address. -/
theorem address_unique {A : Addr q d Q} {s : Word q} {i j : Fin Q}
    (a : atAddress A s i) (b : atAddress A s j) : i = j :=
  binary_inj A.wide (a.symm.trans b)

structure Code (R S : Type) where
  encode : R → S
  decode : S → R
  inverse : Function.LeftInverse decode encode

structure Vacancy (S : Type) where
  vacant : Set S
  vac : S
  empty : vac ∈ vacant

abbrev Block (S : Type) (Q : ℕ) := Fin Q → S
abbrev BlockCode (A S : Type) (Q : ℕ) := Code S (Block A Q)

variable {R S : Type}

def accepted (φ : Code R S) (v : Vacancy R) (w : S) := φ.decode w ≠ v.vac
def occupied (v : Vacancy R) (s : R) := s ∉ v.vacant

/-- The encoding in Definition 4.5 is one-to-one. -/
theorem encode_injective (φ : Code R S) : Function.Injective φ.encode := φ.inverse.injective

/-- A genuinely occupied decoded symbol is accepted, even
when there are several distinct vacant symbols. -/
theorem occupied_accepted {φ : Code R S} {v : Vacancy R} {w : S}
    (on : occupied v (φ.decode w)) : accepted φ v w :=
  fun e => on (e.symm ▸ v.empty)

def majority (v : Block Bool 3) : Bool :=
  (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)

def tripling : BlockCode Bool Bool 3 where
  encode b _ := b
  decode := majority
  inverse := by intro b; cases b <;> rfl

end
end Gacs.Paper
