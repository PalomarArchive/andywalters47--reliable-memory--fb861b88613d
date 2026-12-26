module

public import Gacs.Paper.Frontier.ReceiptFresh

/-! §19.4. Sustained safe ages or silence in the final local quiet interval suffice. Before then arrivals are unrestricted. The deadline need not occur at the same physical time on different pitches. -/

@[expose] public section

namespace Gacs.Paper.Frontier.WorkBand.Loading
open Eleven Twelve Thirteen Seventeen Nineteen Twenty Gacs.Paper.Uniform
open Live Live.Access Live.Desk Template Live.Parity
open scoped Classical Template.Eval
noncomputable section
open Fourteen Fifteen Stage Stage.Ballot
open Systematic
variable {D : Design} {δ : ℝ} {j : Stage D δ}
  {o x : ℤ} {lo hi u w t : Time} {pivot i k : ℕ} {r : Fin 3}

namespace Post
variable {s : Level} {z : Latch} {n : ℕ} {v : Ten.Input View}

theorem boundedTime (s : Level) (x : ℕ) : rawAge s x ≤ x := by
  change x % (2 ^ Store.digits s) % (2 ^ Store.digits s) ≤ x
  exact (Nat.mod_le _ _).trans (Nat.mod_le _ _)

theorem stablePacking (h : legalAt s n z) : legalAt s n (normalize s z) := by
  intro openAt d
  rw [flag] at openAt
  unfold stableAt
  rw [storedTime,retainedAge]
  rcases h openAt d with first|last
  · exact .inl ((Nat.add_le_add_right (boundedTime s _) _).trans first)
  right
  cases e : (z.port d).age with
  | none => rfl
  | some x =>
    rw [e] at last
    have u : Live.margin s < x ∧ x + Live.margin s ≤ s.process := of_decide_eq_true last
    have ok := Store.holds s x (by have := stages s;omega)
    simpa only [Option.map_some,storedAge ok] using last

theorem timely (h : legalAt s n v.center.old.latch)
    (ready : ∀ d, permitted s n v.center.head.age (offer s v d)) :
    legalAt s n (snapshot s v) := by
  apply stablePacking
  unfold hear
  split
  · exact h
  next active =>
    have on : v.center.old.latch.receiving = true := by
      cases p : v.center.old.latch.receiving
      · simp [p] at active
      rfl
    dsimp only
    split
    · intro e;contradiction
    intro _ d
    exact heardStep _ _ (h on d) (ready d)

theorem earliest (h : legalAt s n v.center.old.latch) (age : v.center.head.age = n)
    (possible : n < s.compute) (start : Live.margin s ≤ n) :
    (snapshot s v).receiving = false := by
  rw [snapshot,flag,age]
  cases on : v.center.old.latch.receiving with
  | false => simp [hear,on]
  | true =>
    have stop := current (h on false) (h on true) start
    simp [hear,possible.not_ge,on,stop]
    rfl

end Post

end
end Gacs.Paper.Frontier.WorkBand.Loading

