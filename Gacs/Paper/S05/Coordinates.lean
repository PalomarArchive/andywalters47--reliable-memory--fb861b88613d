module

public import Gacs.Paper.S05.Hierarchy
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Gács §5.1, pp. 42–43. At level k we number the
bases xₖ + z Bₖ by z in ℤ. Use address 1, so parent and
address are quotient and remainder of z+1. -/

@[expose] public section

namespace Gacs.Paper
noncomputable section

variable {T : ℕ → Type} (H : Hierarchy T) (k : ℕ)

def coordinate (p : ℤ) (i : Fin (H.Q k)) : ℤ := p * H.Q k + i.val - 1

def parent (z : ℤ) := (z+1) / (H.Q k : ℤ)

/-- The arity is strictly positive at every level. -/
theorem arity_pos : (0:ℤ) < H.Q k := by
  have := H.interior k
  omega

def address (z : ℤ) : Fin (H.Q k) :=
  ⟨((z+1) % (H.Q k : ℤ)).toNat,by
    have q := arity_pos H k
    have := Int.emod_lt_of_pos (z+1) (arity_pos H k)
    omega⟩

/-- Conversion of the remainder to an address is lossless
on the negative as well as the positive half-line. -/
theorem address_value (z : ℤ) :
    ((address H k z).val : ℤ) = (z+1) % (H.Q k : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (arity_pos H k).ne')

/-- Every lower index belongs to the indicated parent and
address. -/
theorem coordinate_parent (z : ℤ) :
    coordinate H k (parent H k z) (address H k z) = z := by
  rw [coordinate,address_value,parent,Int.ediv_mul_add_emod]
  omega

/-- The quotient and remainder recover both indices of a
child placed at a prescribed parent and address. -/
theorem parent_coordinate (p : ℤ) (i : Fin (H.Q k)) :
    parent H k (coordinate H k p i) = p ∧ address H k (coordinate H k p i) = i := by
  have h : (coordinate H k p i + 1) / (H.Q k : ℤ) = p ∧
      (coordinate H k p i + 1) % (H.Q k : ℤ) = i.val := by
    apply (Int.ediv_emod_unique (arity_pos H k)).mpr
    refine ⟨by unfold coordinate; ring,by omega,by omega⟩
  refine ⟨h.1, Fin.ext ?_⟩
  have e := (address_value H k (coordinate H k p i)).trans h.2
  omega

/-- The two index conventions agree at the actual integer
base of each child. -/
theorem place_seat (p : ℤ) (i : Fin (H.Q k)) :
    seat (place H (k+1) p) (size H k) i = place H k (coordinate H k p i) := by
  simp only [seat,place,coordinate,anchor,size,Nat.cast_mul]
  ring

/-- In particular the lower base is at its own address
inside the upper cell returned by the quotient. -/
theorem parent_seat (z : ℤ) :
    seat (place H (k+1) (parent H k z)) (size H k) (address H k z) = place H k z := by
  rw [place_seat,coordinate_parent]

/-- At each level the chosen center lies at address 1 of
the chosen center in the level above. -/
theorem center_parent : parent H k 0 = 0 ∧ address H k 0 = second H k := by
  simpa only [coordinate,zero_mul,zero_add,second,Nat.cast_one,sub_self] using
    parent_coordinate H k 0 (second H k)

/-- Every noncentral index moves strictly closer to zero
when lifted to the next level. Thus every fixed finite
segment lies in a sufficiently high central body. -/
theorem parent_contracts {z : ℤ} (nz : z ≠ 0) :
    (parent H k z).natAbs < z.natAbs := by
  have q := arity_pos H k
  have big : (3 : ℤ) ≤ H.Q k := by have := H.interior k; omega
  unfold parent
  rcases lt_or_gt_of_ne nz with neg | pos
  · have l : z + 1 ≤ (z+1)/(H.Q k : ℤ) := by
      apply (Int.le_ediv_iff_mul_le q).mpr
      nlinarith
    have r : (z+1)/(H.Q k : ℤ) < 1 :=
      (Int.ediv_lt_iff_lt_mul q).mpr (by omega)
    omega
  · have l : 0 ≤ (z+1)/(H.Q k : ℤ) := Int.ediv_nonneg (by omega) q.le
    have r : (z+1)/(H.Q k : ℤ) < z := by
      apply (Int.ediv_lt_iff_lt_mul q).mpr
      nlinarith
    omega

end
end Gacs.Paper
