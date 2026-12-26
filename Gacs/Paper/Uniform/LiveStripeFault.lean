module

public import Gacs.Paper.Uniform.LiveStripePitch

/-! §19.3 → §§19.5, 20. Two possible physical 21-column
intervals produce at most two adjacent pairs in the JOINT
received word. Undoing a stripe permutation can separate those
indices, but preserves their count for actual RS correction. -/

@[expose] public section

namespace Gacs.Paper.RS.Stripes
open Strong (Word)
noncomputable section
variable {n t b d N : ℕ}


open scoped Classical
variable {p H : ℕ}

theorem covered (a : 2 ≤ p) (start H : ℕ) :
    ∃ base : ℕ, ∀ i k, start ≤ k → k < start+21 → touches p H i k →
      base ≤ i ∧ i < base+2 := by
  let hit := fun i => ∃ k, start ≤ k ∧ k < start+21 ∧ touches p H i k
  by_cases h : ∃ i, hit i
  · obtain ⟨k,b,c,w⟩ := Nat.find_spec h
    refine ⟨Nat.find h,fun i l e f v => ⟨Nat.find_min' h ⟨l,e,f,v⟩,?_⟩⟩
    exact label_bound a w v (by omega) (by omega)
  exact ⟨0,fun i k e f v => (h ⟨i,k,e,f,v⟩).elim⟩

theorem pairs {A : Type} [DecidableEq A] {a : ℕ} {v w : Block A N}
    (enough : 2 ≤ p) (start : Fin a → ℕ)
    (localDamage : ∀ i, v i ≠ w i →
      ∃ j k, start j ≤ k ∧ k < start j+21 ∧ touches p H i.val k) :
    burst 2 a v w := by
  choose base h using fun j => covered enough (start j) H
  refine ⟨base,fun i e => ?_⟩
  obtain ⟨j,k,l,r,u⟩ := localDamage i e
  exact ⟨j,h j i.val k l r u⟩

theorem recover (enough : 2 ≤ p) (start : Fin 2 → ℕ) (E : Place n 4 b)
    (room : n+2*4+1 ≤ 2^width d) (z : Block (Row b d) n)
    (v : Block (Row b d) (n+8))
    (damage : ∀ i, v i ≠ (code d E room).encode z i →
      ∃ j k, start j ≤ k ∧ k < start j+21 ∧ touches p H i.val k) :
    (code d E room).decode v = z :=
  protects d E room z v (burst_apart (pairs enough start damage))


end
end Gacs.Paper.RS.Stripes

