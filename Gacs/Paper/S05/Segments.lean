module

public import Gacs.Paper.S05.Proposition57

/-! Gács, Definition 5.8, p. 44. Concatenation inside
a body is by increasing site, then by increasing field bit.
The recursive segments below are proved to have exactly
this meaning in the original integer coordinates. -/

@[expose] public section

namespace Gacs.Paper
open Gacs.Strong (Word)
noncomputable section

variable {T : ℕ → Type} (H : Hierarchy T) (d : ℕ)

def trackSize : ℕ → ℕ
  | 0 => d
  | k+1 => H.Q k * trackSize k

/-- The field at a given level has one base field's
worth of bits per integer covered by the body. -/
theorem trackSize_eq (k : ℕ) : trackSize H d k = d * size H k := by
  induction k with
  | zero => simp [trackSize,size]
  | succ k ih => rw [trackSize,ih,size,mul_left_comm]

variable {d}

def payload (ρ : ℤ → Word d) : ∀ k, ℤ → Word (trackSize H d k)
  | 0 => ρ
  | k+1 => fun z => concat (fun i : Fin (H.Q k) => payload ρ k (coordinate H k z i))

/-- The level-one payload is the input message itself. -/
theorem payload_bottom (ρ : ℤ → Word d) (x : ℤ) : payload H ρ 0 x = ρ x := rfl

/-- A higher payload is the concatenation of the payloads
of its children with their exact shifted indices. -/
theorem payload_next (ρ : ℤ → Word d) (k : ℕ) (p : ℤ) :
    payload H ρ (k+1) p =
      concat (fun i : Fin (H.Q k) => payload H ρ k (coordinate H k p i)) := rfl

/-- More explicitly, bit j of this long word comes from
site xₖ + zBₖ + ⌊j/d⌋ and bit j modulo d. -/
theorem payload_bit (ρ : ℤ → Word d) (pos : 0 < d)
    (k : ℕ) (z : ℤ) (j : Fin (trackSize H d k)) :
    payload H ρ k z j =
      ρ (place H k z + (j.val / d : ℕ)) ⟨j.val % d,Nat.mod_lt _ pos⟩ := by
  induction k generalizing z with
  | zero =>
    change Fin d at j
    change ρ z j = _
    simp only [place,anchor,size,Nat.cast_one,mul_one,zero_add,Nat.div_eq_of_lt j.isLt,
      Nat.cast_zero,add_zero,Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    change Fin (H.Q k * trackSize H d k) at j
    obtain ⟨⟨i,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    rw [payload_next,concat_apply,ih,← place_seat]
    have a : (finProdFinEquiv (i,b)).val = b.val + d * (size H k * i.val) := by
      change b.val + trackSize H d k * i.val = _
      apply congrArg (b.val + ·)
      rw [trackSize_eq,mul_assoc]
    have m : (finProdFinEquiv (i,b)).val % d = b.val % d := by
      rw [a,add_comm,Nat.mul_add_mod]
    have er : (⟨(finProdFinEquiv (i,b)).val % d,Nat.mod_lt _ pos⟩ : Fin d) =
        ⟨b.val % d,Nat.mod_lt _ pos⟩ := Fin.ext m
    rw [er,a,Nat.add_mul_div_left _ _ pos,seat,Nat.cast_add,Nat.cast_mul]
    congr 1
    ring

/-- In particular the selected payload is the segment ρₖ
starting at xₖ in Definition 5.8. -/
theorem payload_selected (ρ : ℤ → Word d) (pos : 0 < d)
    (k : ℕ) (j : Fin (trackSize H d k)) :
    payload H ρ k 0 j =
      ρ (anchor H k + (j.val / d : ℕ)) ⟨j.val % d,Nat.mod_lt _ pos⟩ := by
  simpa only [place,zero_mul,add_zero] using payload_bit H ρ pos k 0 j

end
end Gacs.Paper
