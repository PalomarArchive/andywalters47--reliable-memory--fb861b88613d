module

public import Gacs.Paper.S17.Joint

/-! Lemma 17.2 needs a domain at its stated deadline, not
merely at one earlier date. Preserve links against mixed old
reads subsequent to recovery. Use lifted signed heights and
allow simultaneous writes selected at different observation dates. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

def linked (a b : ℤ) := a = b + 1 ∨ b = a + 1

def sameSign (a b : ℤ) := (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)

variable {n t u : ℕ} {x y : ℕ → ℤ}

def motion (x : ℕ → ℤ) (t : ℕ) := x (t+1) - x t

def isolatedRead (x y : ℕ → ℤ) (n : ℕ) :=
  ∀ t, t < n → (∀ i, i ≤ t → linked (x i) (y i)) → x (t+1) ≠ x t →
    ∃ u, u ≤ t ∧ (∀ i, u ≤ i → i ≤ t → x i = x t) ∧
      (linked (x u) (y u) → linked (x (t+1)) (y u)) ∧
      ∀ i, u ≤ i → i ≤ t → sameSign (motion x t) (motion y i)

/-- Exchanging the two ends of a height edge is harmless. -/
theorem reverse_link {a b : ℤ} (h : linked a b) : linked b a := Or.symm h

/-- A nontrivial individually legal step has size two. -/
theorem size_two {a b z : ℤ} (h : linked a b) (p : linked z b) (e : z ≠ a) :
    z-a = 2 ∨ z-a = -2 := by unfold linked at h p; omega

/-- A stale checked update tests correctly against the present
neighbour. Any incompatible intervening movement would have
needed the opposite sign. -/
theorem still_step (h : x (t+1) ≠ x t →
    ∃ u, u ≤ t ∧ (∀ i, u ≤ i → i ≤ t → x i = x t) ∧
      (linked (x u) (y u) → linked (x (t+1)) (y u)) ∧
      ∀ i, u ≤ i → i ≤ t → sameSign (motion x t) (motion y i))
    (z : ∀ i, i ≤ t → linked (x i) (y i)) :
    linked (x (t+1)) (y t) ∧ sameSign (motion x t) (motion y t) := by
  by_cases e : x (t+1) = x t
  · rw [e]
    refine ⟨z _ le_rfl,?_⟩
    unfold sameSign motion
    omega
  obtain ⟨u,m,c,p,r⟩ := h e
  have v := p (z u m)
  have b := z u m
  rw [c u le_rfl m] at b
  have d := size_two b v e
  have q : ∀ i, u ≤ i → i ≤ t → y i = y u := by
    intro i p₀
    induction i, p₀ using Nat.le_induction with
    | base => intro; rfl
    | succ i g ih =>
      intro k
      have a := ih (by omega)
      have f := r i g (by omega)
      have w := z _ k
      rw [c _ (by omega) k] at w
      unfold linked at b v w
      unfold sameSign motion at f
      omega
  exact ⟨by rw [q _ m le_rfl]; exact v,r t m le_rfl⟩

/-- The pointwise lemma for a completely checked history. -/
theorem still_good (h : isolatedRead x y n) (l : t < n)
    (z : ∀ i, i ≤ t → linked (x i) (y i)) :
    linked (x (t+1)) (y t) ∧ sameSign (motion x t) (motion y t) :=
  still_step (h t l z) z

/-- Antecedent checks and exclusion of overlapping opposite
motion suffice up to every subsequent date, with both endpoints
allowed to switch together. -/
theorem glued (g : linked (x 0) (y 0))
    (p : isolatedRead x y n) (q : isolatedRead y x n) :
    ∀ t, t ≤ n → linked (x t) (y t) := by
  suffices ∀ k, k ≤ n → ∀ t, t ≤ k → linked (x t) (y t) from this _ le_rfl
  intro k
  induction k with
  | zero =>
    intro _ t m
    rw [Nat.eq_zero_of_le_zero m]
    exact g
  | succ k ih =>
    intro f t m
    have z := ih (by omega)
    rcases eq_or_lt_of_le m with rfl|d
    · obtain ⟨a,e⟩ := still_good p f z
      have b := (still_good q f (fun j l => reverse_link (z j l))).1
      have c := z k le_rfl
      unfold linked at a b c ⊢
      unfold sameSign motion at e
      omega
    exact z t (by omega)

end
end Gacs.Paper.Seventeen
