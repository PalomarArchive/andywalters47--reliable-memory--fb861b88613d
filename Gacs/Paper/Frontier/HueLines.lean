module

public import Gacs.Paper.Frontier.HueStay

/-! §21.12. A cell is followed back in time, each time to the neighbor on the same side, which stood next to it.
Two such lines on different grids never cross: cells which stand at the same date do not overlap.
So the later line, if it starts further in, ends further in. No rule of the medium is read. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open Eleven Twelve Ten
noncomputable section
variable {on : ℤ → Time → Prop} {B x y : ℤ} {n m : ℕ} {c d : ℕ → Time}

/-- From date c 0 back to c (n+1). The i-th cell stands from c (i+1) until just before c i, where cell i-1 begins.
A parent need only stand up to the birth of its child. -/
structure Line (on : ℤ → Time → Prop) (B x : ℤ) (n : ℕ) (c : ℕ → Time) : Prop where
  back : ∀ i ≤ n, c (i+1) < c i
  stands : ∀ i ≤ n, ∀ v ∈ Set.Ico (c (i+1)) (c i), on (x+i*B) v

theorem Line.first (X : Line on B x n c) : ∀ i ≤ n+1, c i ≤ c 0 := by
  intro i
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i ih => exact fun h => (X.back i (by omega)).le.trans (ih (by omega))

/-- Lines going to the right keep their order as long as both last. -/
theorem Line.order (pos : 0 < B) (legal : ∀ v a b, on a v → on b v → a < b → a+B ≤ b)
    (X : Line on B x n c) (Y : Line on B y m d) (later : c 0 ≤ d 0) (right : x < y)
    (off : ∀ k : ℤ, y ≠ x+k*B) :
    ∀ i ≤ n, ∀ j ≤ m, ∀ v, v ∈ Set.Ico (c (i+1)) (c i) → v ∈ Set.Ico (d (j+1)) (d j) →
      x+i*B < y+j*B := by
  suffices ∀ s i j : ℕ, i+j = s → i ≤ n → j ≤ m → ∀ v, v ∈ Set.Ico (c (i+1)) (c i) →
      v ∈ Set.Ico (d (j+1)) (d j) → x+i*B < y+j*B from
    fun i hi j hj v a b => this _ i j rfl hi hj v a b
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro i j e hi hj v a b
    rcases i with _|i
    · have : (0:ℤ) ≤ (j:ℤ)*B := by positivity
      simp only [Nat.cast_zero,zero_mul,add_zero]
      omega
    have top : c (i+1) < c 0 := (X.back i (by omega)).trans_le (X.first i (by omega))
    have there : c (i+1) ∈ Set.Ico (c (i+1)) (c i) := ⟨le_rfl,X.back i (by omega)⟩
    rcases lt_trichotomy (c (i+1)) (d j) with up|up|up
    · have here : c (i+1) ∈ Set.Ico (d (j+1)) (d j) := ⟨b.1.trans a.2.le,up⟩
      have old := ih (i+j) (by omega) i j rfl (by omega) hj _ there here
      have gap := legal _ _ _ (X.stands i (by omega) _ there) (Y.stands j hj _ here) old
      have ne := off ((i:ℤ)+1-j)
      push_cast at gap ⊢
      refine lt_of_le_of_ne (by linarith) fun eq => ne ?_
      linarith
    · rcases j with _|j
      · exact (top.not_ge (later.trans up.ge)).elim
      have here : c (i+1) ∈ Set.Ico (d (j+1)) (d j) := ⟨up.ge,up.trans_lt (Y.back j (by omega))⟩
      have old := ih (i+j) (by omega) i j rfl (by omega) (by omega) _ there here
      push_cast
      linarith
    rcases j with _|j
    · exact (up.not_ge (top.le.trans later)).elim
    have here : d (j+1) ∈ Set.Ico (c (i+1+1)) (c (i+1)) := ⟨a.1.trans b.2.le,up⟩
    have there' : d (j+1) ∈ Set.Ico (d (j+1)) (d j) := ⟨le_rfl,Y.back j (by omega)⟩
    have old := ih (i+1+j) (by omega) (i+1) j rfl hi (by omega) _ here there'
    push_cast at old ⊢
    linarith

#print axioms Line.order
end
end Gacs.Paper.Frontier
