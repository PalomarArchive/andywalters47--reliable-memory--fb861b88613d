module

public import Gacs.Paper.Uniform.Integer

/-! I → Upper.emit. Read the given Binary.format with ordinary
unsigned remainder and quotient. Building the output uses the
inverse multiply and add. These operations are all charged in
the expression interpreter. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Template
open Nine Twelve Frontier
open Binary (Format)
open Strong (Word)
open scoped Classical
noncomputable section

def numberOf {A : Type} (a : Format A) (v : A) := Nat.ofBits (a.put v)

theorem numberOf_bit (v : Bool) : numberOf Binary.bit v = v.toNat := by
  cases v <;> decide

theorem numberOf_fin (n : ℕ) (v : Fin n) : numberOf (Binary.number n) v = v.val :=
  Binary.unpack _ _

theorem numberOf_kind (v : Kind) : numberOf Binary.kind v = v.strength :=
  numberOf_fin 8 ⟨v.strength,by
    cases v <;> first | decide | (rename_i j; cases j <;> decide)⟩

theorem first {m n : ℕ} (a : Word m) (b : Word n) :
    Nat.ofBits (Fin.append a b) % 2^m = Nat.ofBits a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases e : i < m
  · rw [decide_eq_true e,Bool.true_and,Nat.testBit_ofBits_lt _ _ (by omega),
      Nat.testBit_ofBits_lt _ _ e]
    exact Fin.append_left _ _ ⟨i,e⟩
  rw [decide_eq_false e,Bool.false_and,Nat.testBit_ofBits_ge _ _ (by omega)]

theorem last {m n : ℕ} (a : Word m) (b : Word n) :
    Nat.ofBits (Fin.append a b) / 2^m = Nat.ofBits b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_add,Nat.add_comm i m]
  by_cases e : i < n
  · rw [Nat.testBit_ofBits_lt _ _ (by omega),Nat.testBit_ofBits_lt _ _ e]
    exact Fin.append_right _ _ ⟨i,e⟩
  rw [Nat.testBit_ofBits_ge _ _ (by omega),Nat.testBit_ofBits_ge _ _ (by omega)]

theorem numberOf_pair {A B : Type} (a : Format A) (b : Format B) (x : A) (y : B) :
    numberOf (Binary.pair a b) (x,y) = numberOf a x + 2^a.width * numberOf b y := by
  have k := Nat.div_add_mod (Nat.ofBits (Fin.append (a.put x) (b.put y))) (2^a.width)
  rw [first,last,add_comm] at k
  exact k.symm

variable {α β : Sample → Type} {d : ℕ}
  {A : ∀ x : Sample, Format (α x)} {B : ∀ x : Sample, Format (β x)}
  {a : ∀ x : Sample, α x} {b : ∀ x : Sample, β x}

abbrev Block (d : ℕ) (A : ∀ x : Sample, Format (α x)) (a : ∀ x : Sample, α x) :=
  Num d (fun x => numberOf (A x) (a x))

abbrev Radix (d : ℕ) (A : ∀ x : Sample, Format (α x)) :=
  Num d (fun x => 2^(A x).width)

def Radix.pair (l : Radix d A) (r : Radix d B) :
    Radix (d+1) (fun x => Binary.pair (A x) (B x)) :=
  (l.mul r).rename (fun _ => (pow_add _ _ _).symm)

def Block.pair (n : Radix d A) (l : Block (d+1) A a) (r : Block d B b) :
    Block (d+2) (fun x => Binary.pair (A x) (B x)) (fun x => (a x,b x)) :=
  (l.add (n.mul r)).rename (fun _ => (numberOf_pair _ _ _ _).symm)

def Block.left (A : ∀ x : Sample, Format (α x)) (B : ∀ x : Sample, Format (β x))
    (z : ∀ x : Sample, α x × β x) (n : Radix d A)
    (r : Block d (fun x => Binary.pair (A x) (B x)) z) :
    Block (d+1) A (fun x => (z x).1) :=
  (r.mod n).rename (fun _ => first _ _)

def Block.right (A : ∀ x : Sample, Format (α x)) (B : ∀ x : Sample, Format (β x))
    (z : ∀ x : Sample, α x × β x) (n : Radix d A)
    (r : Block d (fun x => Binary.pair (A x) (B x)) z) :
    Block (d+1) B (fun x => (z x).2) :=
  (r.div n).rename (fun _ => last _ _)

def Block.bit {b : Sample → Bool} (u : Block d (fun _ => Binary.bit) b) : Bit d b :=
  u.rename (fun _ => numberOf_bit _)
def Block.fin {n : Sample → ℕ} {a : ∀ x : Sample, Fin (n x)}
    (u : Block d (fun x => Binary.number (n x)) a) :
    Num d (fun x => (a x).val) := u.rename (fun _ => numberOf_fin _ _)
def Block.rank {k : Sample → Kind} (u : Block d (fun _ => Binary.kind) k) : Rank d k :=
  u.rename (fun _ => numberOf_kind _)

def Bit.pack {b : Sample → Bool} (u : Bit d b) : Block d (fun _ => Binary.bit) b :=
  u.rename (fun _ => (numberOf_bit _).symm)
def Num.pack {n : Sample → ℕ} (a : ∀ x : Sample, Fin (n x)) (u : Num d (fun x => (a x).val)) :
    Block d (fun x => Binary.number (n x)) a :=
  u.rename (fun _ => (numberOf_fin _ _).symm)
def Rank.pack {k : Sample → Kind} (u : Rank d k) : Block d (fun _ => Binary.kind) k :=
  u.rename (fun _ => (numberOf_kind _).symm)

def Block.ite {p : Sample → Prop} [DecidablePred p] {b : ∀ x, α x}
    (c : Gate d p) (l : Block d A a) (r : Block d A b) :
    Block (d+2) A (fun x => if p x then a x else b x) :=
  (choose c l r).rename (by intro x; by_cases e : p x <;> simp [e])

end
end Gacs.Paper.Uniform.Template
