module

public import Gacs.Paper.S17.WholePort

/-! §16.4 → §20.2. An interior age gives room even at the more distant end. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- Before a cut each extra pitch increases age by at most one. -/
theorem pitch_distance {f : ℕ → Cell s} {n i : ℕ}
    (row : onePeriod true f s.Q) (on : i < s.Q)
    (k : ℕ) (limit : k < s.Q) (left : i ≤ k+n) (right : k ≤ i+n) :
    (f k).age.val ≤ (f i).age.val + n := by
  induction n generalizing k with
  | zero =>
    have eq : k = i := by omega
    rw [eq,Nat.add_zero]
  | succ n step =>
    rcases lt_trichotomy k i with l|e|l
    · have q := row.2 k (by omega)
      have h := step (k+1) (by omega) (by omega) (by omega)
      unfold common Thirteen.layer at q
      omega
    · rw [e]; omega
    cases k with
    | zero => omega
    | succ k =>
      have q := row.2 k limit
      have h := step k (by omega) (by omega) (by omega)
      unfold common Thirteen.layer at q
      omega

/-- One interior clock below the end band leaves at least two
nonterminal readings available on every pitch, including itself. -/
theorem whole_early {i k : ℕ} (row : members r h x t)
    (inside : 0 < i ∧ i+1 < s.Q) (on : k < s.Q)
    (young : (stateRow r h x t i).age.val+s.Q < s.U) :
    (stateRow r h x t k).age.val + 1 < s.U-1 := by
  have q := pitch_distance (s:=s) (i:=i) (n:=s.Q-2)
    row.2.1 (by omega) k on (by omega) (by omega)
  omega

end
end Gacs.Paper.Frontier
