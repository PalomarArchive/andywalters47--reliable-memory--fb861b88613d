module

public import Gacs.Paper.S05.Fitted
public import Gacs.Paper.S04.Recognition

/-! Gács §5.1, pp. 42–44 and §5.3, p. 46(c).
Configurations carried by the shifted lattices of (5.5).
The distinguished vacant symbol is used outside them.
Occupancy, coverage and decoding are distinct statements. -/

@[expose] public section

namespace Gacs.Paper
open scoped Classical
noncomputable section

variable {T : ℕ → Type} (H : Hierarchy T) (v : ∀ k, Vacancy (T k))
    (w : LatticeRows T)

def expand (k : ℕ) (x : ℤ) : T k :=
  if e : ∃ z, x = place H k z then w k e.choose else (v k).vac

def full := ∀ k z, occupied (v k) (w k z)

/-- The enumeration of each shifted lattice is strictly
increasing, even when its offset is negative. -/
theorem place_increasing (k : ℕ) : StrictMono (place H k) := by
  intro i j lt
  exact add_lt_add_right (mul_lt_mul_of_pos_right lt (by exact_mod_cast size_pos H k)) _

/-- Expansion leaves every carried symbol unchanged at its
own base. -/
theorem expand_place (k : ℕ) (z : ℤ) : expand H v w k (place H k z) = w k z := by
  have ex : ∃ y, place H k z = place H k y := ⟨z,rfl⟩
  rw [expand,dite_eq_left ex]
  exact congrArg (w k) ((place_increasing H k).injective ex.choose_spec.symm)

/-- Every nonblank position belongs to the shifted lattice. -/
theorem expand_support (k : ℕ) (x : ℤ) (nz : expand H v w k x ≠ (v k).vac) :
    ∃ z, x = place H k z := by
  by_contra none
  exact nz (dite_eq_right none)

/-- Two occupied bases have disjoint bodies. -/
theorem expand_separated (k : ℕ) : separated (v k) (size H k) (expand H v w k) := by
  intro x y hx hy lt
  obtain ⟨a,rfl⟩ := expand_support H v w k x (fun e => hx (e.symm ▸ (v k).empty))
  obtain ⟨b,rfl⟩ := expand_support H v w k y (fun e => hy (e.symm ▸ (v k).empty))
  have ord : a < b := (place_increasing H k).lt_iff_lt.mp lt
  have := (place_increasing H k).monotone (show a + 1 ≤ b by omega)
  simpa only [place,add_mul,one_mul,add_assoc] using this

/-- Every integer lies in a body of the shifted lattice. -/
theorem place_covers (k : ℕ) (x : ℤ) : ∃ z, x ∈ body (place H k z) (size H k) := by
  let z := (x-anchor H k) / (size H k : ℤ)
  have pos : (0:ℤ) < size H k := by exact_mod_cast size_pos H k
  have a := (Int.le_ediv_iff_mul_le pos).mp
    (show z ≤ (x-anchor H k) / (size H k : ℤ) from le_rfl)
  have b := (Int.ediv_lt_iff_lt_mul pos).mp
    (show (x-anchor H k) / (size H k : ℤ) < z+1 from lt_add_one _)
  rw [add_mul,one_mul] at b
  refine ⟨z,?_⟩
  simp only [body,Set.mem_Ico,place]
  omega

variable {H v w}

/-- If each lattice state is occupied, the expanded
configuration covers the whole integer line. -/
theorem expand_covers (H : Hierarchy T) (on : full v w) (k : ℕ) :
    coversLine (v k) (size H k) (expand H v w k) := by
  intro y
  obtain ⟨z,e⟩ := place_covers H k y
  refine ⟨_,?_,e⟩
  rw [expand_place]
  exact on k z

/-- With occupied carried symbols every vacant site has
the distinguished blank, even for a larger vacancy set. -/
theorem expand_gaps (H : Hierarchy T) (on : full v w) (k : ℕ) :
    canonicalGaps (v k) (expand H v w k) := by
  intro x off
  by_contra nz
  obtain ⟨z,rfl⟩ := expand_support H v w k x nz
  rw [expand_place] at off
  exact on k z off

/-- The block identity between lattice rows is precisely
the emission rule of Definition 4.16 at occupied bases. -/
theorem expand_emits (v : ∀ k, Vacancy (T k)) (e : writes H w) (k : ℕ) :
    emits (H.φ k) (v (k+1)) (size H k) (expand H v w (k+1)) (expand H v w k) := by
  intro x hx
  obtain ⟨z,rfl⟩ := expand_support H v w (k+1) x
    (fun eq => hx (eq.symm ▸ (v (k+1)).empty))
  funext i
  rw [segment,place_seat,expand_place,expand_place,e k z i]

/-- With full occupancy on the shifted lattices, every
nonblank lower state comes from a genuine occupied parent. -/
theorem expand_fill (H : Hierarchy T) (on : full v w) (k : ℕ) :
    filled (v (k+1)) (size H k) (H.Q k) (v k).vac
      (expand H v w (k+1)) (expand H v w k) := by
  intro x hx
  obtain ⟨z,rfl⟩ := expand_support H v w k x hx
  refine ⟨_,?_,_,(parent_seat H k z).symm⟩
  rw [expand_place]
  exact on _ _

/-- The prescribed state of the fitted sequence occurs
at the actual selected base of each expanded limit row. -/
theorem expand_anchor (H : Hierarchy T) (v : ∀ k, Vacancy (T k))
    (s : ∀ k, T k) (k : ℕ) : expand H v (limitRow H s) k (anchor H k) = s k := by
  simpa only [place,zero_mul,add_zero] using
    (expand_place H v (limitRow H s) k 0).trans (limit_center H s k)

end
end Gacs.Paper
