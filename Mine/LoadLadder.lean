module

public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

/-! Counting core of the load ladder. List the refills of a hole in order of date.
A refill carries at most its parent's load plus one, and an old parent carries load 0.
While no refilled pitch has been lost, no pitch is refilled twice, so no load exceeds
the number of pitches in the hole. No physical fact is assumed here. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Ladder

theorem rank_load {N : ℕ} {load : ℕ → ℕ}
    (born : ∀ n < N, load n ≤ 1 ∨ ∃ m < n, load n ≤ load m + 1) :
    ∀ n < N, load n ≤ n+1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n prev =>
    intro h
    rcases born n h with one|⟨m,lt,le⟩
    · omega
    have := prev m lt (lt.trans h)
    omega

theorem load_le_width {α : Type*} [DecidableEq α] {N : ℕ} {load : ℕ → ℕ}
    (hole : Finset α) (pos : ℕ → α)
    (inside : ∀ n < N, pos n ∈ hole)
    (once : ∀ m < N, ∀ n < N, pos m = pos n → m = n)
    (born : ∀ n < N, load n ≤ 1 ∨ ∃ m < n, load n ≤ load m + 1) :
    ∀ n < N, load n ≤ hole.card := by
  intro n h
  have few : (Finset.range (n+1)).card ≤ hole.card := by
    apply Finset.card_le_card_of_injOn pos
    · intro m hm
      exact inside m (by have := Finset.mem_range.mp hm; omega)
    intro a ha b hb eq
    have la : a < n+1 := by simpa using ha
    have lb : b < n+1 := by simpa using hb
    exact once a (by omega) b (by omega) eq
  rw [Finset.card_range] at few
  exact (rank_load born n h).trans few

end Gacs.Paper.Frontier.Ladder
#print axioms Gacs.Paper.Frontier.Ladder.load_le_width
