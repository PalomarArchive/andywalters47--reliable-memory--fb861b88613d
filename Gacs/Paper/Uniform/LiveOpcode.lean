module

public import Gacs.Paper.Uniform.LiveRepair

/-! I → F. Recover a descriptor from the actual word
broadcast by the three votes. Both the upper payload index
and the mailbox offset are checked. The argument applies
even to a noncanonical old command. -/

@[expose] public section

namespace Gacs.Paper.Uniform.Live.Instruction
open Twelve Twenty Template
open scoped Classical
noncomputable section

variable {s : Level} (b : Bus s) (n : ℕ)

def word := b.fields (fun _ => false) (fun _ => false)
  (Fin.append (fun _ : Fin b.portBits => false) (fun i => n.testBit i.val))

theorem digit (i : Fin b.orderBits) : b.order (word b n) i = n.testBit i.val := by
  simp only [Bus.order,word,Bus.fields,Bus.tail,Fin.append_right]

theorem bit {k : ℕ} (h : k < b.orderBits) :
    b.bitAt (word b n) k = decide (n/2^k%2 = 1) := by
  rw [Bus.bitAt,dite_eq_left h,digit]
  rw [← Nat.testBit_zero,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
  rfl

theorem data {k w : ℕ} (h : k+w ≤ b.orderBits) :
    b.read (word b n) k w = n/2^k%2^w := by
  have exact : b.Holds (word b n) k w (n/2^k%2^w) := by
    refine ⟨h,fun i g => ?_⟩
    rw [Bus.bitAt,dite_eq_left (by omega),digit,Nat.testBit_mod_two_pow,
      decide_eq_true g,Bool.true_and,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]
  exact exact.value (Nat.mod_lt _ (by positivity))

def flag {s : Level} (j : Bool) := if j then 2+Bus.copyBits s else 2

def extract (s : Level) (n : ℕ) (j : Bool) : Pair :=
  let a := flag (s := s) j
  let i := n/2^(a+1)%2^Bus.payloadBits s
  let k := n/2^(a+1+Bus.payloadBits s)%2^Bus.mailboxBits s
  if n/2%2 = 1 ∧ n/2^a%2 = 1 ∧ i < s.next.P ∧ k < mailCount s then some (i,k)
  else none

def coords (v : Option (Piece s × Box s)) : Pair :=
  v.map (fun y => (y.1.val,y.2.val))

def entry {k w : ℕ} (c : Command s k w) (j : Bool) :=
  if j then c.fromMail else c.toMail

theorem active : b.tag (word b n) true = decide (n/2%2 = 1) := by
  change b.order (word b n) ⟨1,_⟩ = _
  rw [digit]
  change n.testBit 1 = decide (n/2^1%2 = 1)
  rw [← Nat.testBit_zero,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

private theorem accept (p q : Prop) [Decidable p] [Decidable q] (i k : ℕ) :
    coords (s := s) (if p then (if q then (if a : i < s.next.P then
      if b : k < mailCount s then some (⟨i,a⟩,⟨k,b⟩) else none else none) else none) else none)
      = if p ∧ q ∧ i < s.next.P ∧ k < mailCount s then some (i,k) else none := by
  by_cases u : p <;> by_cases v : q <;> by_cases a : i < s.next.P <;>
    by_cases c : k < mailCount s <;> simp [coords,u,v,a,c]

theorem read (j : Bool) :
    coords (entry (b.command (word b n)) j) = extract s n j := by
  have h : flag (s := s) j + Bus.copyBits s ≤ b.orderBits := by
    unfold flag Bus.orderBits
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  have d : 0 < Bus.copyBits s := by unfold Bus.copyBits; omega
  have e := bit b n (k := flag (s := s) j) (by omega)
  have q := data b n (k := flag (s := s) j+1) (w := Bus.payloadBits s)
    (by unfold Bus.copyBits at h; omega)
  have v := data b n (k := flag (s := s) j+1+Bus.payloadBits s)
    (w := Bus.mailboxBits s) (by unfold Bus.copyBits at h; omega)
  have a : entry (b.command (word b n)) j = if b.tag (word b n) true then
      b.pair (word b n) j else none := by
    unfold Bus.command
    split <;> cases j <;> rfl
  rw [a,active]
  unfold flag at e q v
  simp only [Bus.pair,extract,flag,e,q,v,decide_eq_true_eq]
  exact accept _ _ _ _

end
end Gacs.Paper.Uniform.Live.Instruction
