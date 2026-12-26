module

public import Gacs.Paper.S05.Lattice

/-! Gács pp. 31, 42–44. Give Definition 4.16 an explicit
total encoder, using Vac off emitted seats. On valid upper
configurations every emitted seat has a unique owner. This
is used for backwards composition in Proposition 5.7. -/

@[expose] public section

namespace Gacs.Paper
open scoped Classical
noncomputable section

variable {A S : Type} {B Q : ℕ} {v : Vacancy S}
    {a : Config ℤ S} {φ : BlockCode A S Q}

def owner (v : Vacancy S) (B Q : ℕ) (a : Config ℤ S) (x : ℤ)
    (c : ℤ × Fin Q) := occupied v (a c.1) ∧ x = seat c.1 B c.2

def encodeConfig (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ) (idle : A)
    (a : Config ℤ S) (x : ℤ) : A :=
  if e : ∃ c, owner v B Q a x c then φ.encode (a e.choose.1) e.choose.2 else idle

/-- A lower base belongs to at most one cell and address
in an upper configuration with disjoint bodies. -/
theorem unique_owner (pos : 0 < B) (sep : separated v (Q*B) a)
    {x : ℤ} {c d : ℤ × Fin Q} (h : owner v B Q a x c) (g : owner v B Q a x d) :
    c = d := by
  obtain ⟨y,i⟩ := c
  obtain ⟨z,j⟩ := d
  obtain ⟨hy,ey⟩ := h
  obtain ⟨hz,ez⟩ := g
  change x = seat y B i at ey
  change x = seat z B j at ez
  have eq : y = z := by
    by_contra diff
    refine Set.disjoint_left.mp (disjoint_body sep diff hy hz)
      (show x ∈ body y (Q*B) from ?_) ?_
    · rw [ey]
      exact seat_inside _ _ pos
    · rw [ez]
      exact seat_inside _ _ pos
  subst z
  have same := seat_injective pos (ey.symm.trans ez)
  rw [same]

/-- The total encoder carries out the prescribed block
operation at every occupied parent on valid inputs. -/
theorem encode_emits (φ : BlockCode A S Q) (idle : A)
    (pos : 0 < B) (sep : separated v (Q*B) a) :
    emits φ v B a (encodeConfig φ v B idle a) := by
  intro y on
  funext i
  have hy : owner v B Q a (seat y B i) (y,i) := ⟨on,rfl⟩
  have ex : ∃ c, owner v B Q a (seat y B i) c := ⟨_,hy⟩
  rw [segment,encodeConfig,dite_eq_left ex,unique_owner pos sep ex.choose_spec hy]

/-- The total encoder is blank at every site having no owner. -/
theorem encode_fill (φ : BlockCode A S Q) (v : Vacancy S) (B : ℕ) (idle : A)
    (a : Config ℤ S) : filled v B Q idle a (encodeConfig φ v B idle a) := by
  intro x nz
  by_cases ex : ∃ c, owner v B Q a x c
  · obtain ⟨⟨y,i⟩,on,e⟩ := ex
    exact ⟨y,on,i,e⟩
  exact (nz (dite_eq_right ex)).elim

/-- Any row realizing exactly the required emissions with
the stated blank fill agrees with the total encoder. -/
theorem encode_eq {idle : A} {w : Config ℤ A}
    (emit : emits φ v B a w) (fill : filled v B Q idle a w) :
    encodeConfig φ v B idle a = w := by
  funext x
  by_cases ex : ∃ c, owner v B Q a x c
  · rw [encodeConfig,dite_eq_left ex]
    have e := congrFun (emit ex.choose.1 ex.choose_spec.1) ex.choose.2
    change w (seat ex.choose.1 B ex.choose.2) = _ at e
    rw [← e,← ex.choose_spec.2]
  rw [encodeConfig,dite_eq_right ex]
  by_contra ne
  obtain ⟨y,on,i,e⟩ := fill x (Ne.symm ne)
  exact ex ⟨(y,i),on,e⟩

variable {T : ℕ → Type} {H : Hierarchy T} {u : ∀ k, Vacancy (T k)}
    {s : ∀ k, T k} {w : LatticeRows T}

def encoder (H : Hierarchy T) (u : ∀ k, Vacancy (T k)) (k : ℕ) :=
  encodeConfig (H.φ k) (u (k+1)) (size H k) (u k).vac

/-- Extension by the vacant symbol agrees with physical
encoding of the level above when all carried states are
occupied. The equality holds at every integer. -/
theorem encode_expansion (e : writes H w) (on : full u w) (k : ℕ) :
    encoder H u k (expand H u w (k+1)) = expand H u w k :=
  encode_eq (expand_emits u e k) (expand_fill H on k)

end
end Gacs.Paper
