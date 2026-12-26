module

public import Gacs.Paper.S03.Memory

/-! Gács, math/0003117v2, §3.2 pp. 22–23. Standard alphabet,
specification and the standard transition convention. The
three-color computation case is separate from the arbitrary
finite equality colors used by the memory theorem (§13.2). -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word)
noncomputable section

inductive Letter
  | zero | one | delimiter | star
  deriving DecidableEq

def standard : Word 2 ≃ Letter where
  toFun v := match v 0, v 1 with
    | false, false => .zero
    | false, true => .one
    | true, false => .delimiter
    | true, true => .star
  invFun
    | .zero => ![false,false]
    | .one => ![false,true]
    | .delimiter => ![true,false]
    | .star => ![true,true]
  left_inv := by decide
  right_inv := by intro a; cases a <;> rfl

abbrev StringOf (n : ℕ) := Fin n → Letter

def specifies {n : ℕ} (r s : StringOf n) :=
  ∀ i, r i ≠ .star → s i = r i

variable {n : ℕ} {r s t : StringOf n}

/-- Specifying a specified word cannot lose a previously
specified symbol. -/
theorem specifies_trans (h : specifies r s) (k : specifies s t) : specifies r t := by
  intro i v
  exact (k i (by rwa [h i v])).trans (h i v)

/-- Mutual specification determines even the positions of
the unconstrained symbols. -/
theorem specifies_antisymm (h : specifies r s) (k : specifies s r) : r = s := by
  funext i
  by_cases a : r i = .star
  · by_cases b : s i = .star
    · rw [a,b]
    · exact k i b
  · exact (h i a).symm

structure Standard {n : ℕ} (Tr : Transition (StringOf n))
    {i o : ℕ} (input : StringOf n → StringOf i) (output : StringOf n → StringOf o) : Prop where
  preserve : ∀ l c r, input (Tr (l,c,r)) = input c
  monotone : ∀ h : History ℤ (StringOf n), trajectory Tr h →
    ∀ x t, specifies (output (h x t)) (output (h x (t+1)))
  delimiter : ∀ l c r, (∀ j, input c j = .delimiter) → Tr (l,c,r) = c
  quiet : let a : StringOf n := fun _ => .star
          Tr (a,a,a) = a

/-- The trajectory requirement for monotone output in
Definition 3.5 is equivalent on the line to a local condition
on every input triple. -/
theorem monotone_iff {o : ℕ} (Tr : Transition (StringOf n)) (out : StringOf n → StringOf o) :
    (∀ h : History ℤ (StringOf n), trajectory Tr h →
      ∀ x t, specifies (out (h x t)) (out (h x (t+1)))) ↔
    ∀ l c r, specifies (out c) (out (Tr (l,c,r))) := by
  constructor
  · intro e l c r
    let a : Config ℤ (StringOf n) := fun x => if x = 0 then c else if x < 0 then l else r
    have w := e _ (evolve_trajectory Tr a) 0 0
    rw [equation Tr a 0 (t := 0+1) (by simp)] at w
    simp only [intended,add_tsub_cancel_right,triple,atTime,hold,Nat.floor_zero,evolve]
      at w
    exact w
  · intro h η ok x t
    have eq := ok.2 ⌊t⌋₊ x
    rw [intended,add_tsub_cancel_right] at eq
    rw [ok.1 x (t+1),Nat.floor_add_one (zero_le : 0 ≤ t),Nat.cast_add,Nat.cast_one,eq,ok.1 x t]
    exact h _ _ _

inductive Color
  | left | center | right
  deriving DecidableEq

def paint (n : ℕ) (x : ℤ) :=
  if x < 0 then Color.left else if x < n then Color.center else Color.right

/-- The infinite-space case of Definition 3.6, using the
original length n for colors as printed on page 23 and the
encoded length for placing the payload. -/
def init {S : Type} (n : ℕ) (encoded : List S) (latent : S) (setColor : Color → S → S)
    (x : ℤ) :=
  setColor (paint n x) (if x < 0 then latent else encoded[x.toNat]?.getD latent)

end
end Gacs.Paper
