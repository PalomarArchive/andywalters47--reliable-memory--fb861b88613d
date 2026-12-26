module

public import Gacs.Paper.S17.WholeAge
public import Finish.RowOn
public import Finish.On.WholePort

/-! CLAUDE_1, 23 December 2026. WholeAge with the clocks read in the present window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

/-- Before a cut each extra pitch increases age by at most one. -/
theorem pitch_distanceOn {f : ℕ → Cell s} {n i : ℕ}
    (row : onePeriodOn true f s.Q) (on : i < s.Q)
    (k : ℕ) (limit : k < s.Q) (left : i ≤ k+n) (right : k ≤ i+n) :
    (f k).age.on ≤ (f i).age.on + n := by
  induction n generalizing k with
  | zero =>
    have eq : k = i := by omega
    rw [eq,Nat.add_zero]
  | succ n step =>
    rcases lt_trichotomy k i with l|e|l
    · have q := row.2 k (by omega)
      have h := step (k+1) (by omega) (by omega) (by omega)
      unfold commonOn layerOn at q
      omega
    · rw [e]; omega
    cases k with
    | zero => omega
    | succ k =>
      have q := row.2 k limit
      have h := step k (by omega) (by omega) (by omega)
      unfold commonOn layerOn at q
      omega

/-- One interior clock below the end band leaves at least two
nonterminal readings available on every pitch, including itself. -/
theorem whole_earlyOn {i k : ℕ} (row : rowOn r h x t)
    (inside : 0 < i ∧ i+1 < s.Q) (on : k < s.Q)
    (young : (stateRow r h x t i).age.on+s.Q < s.U) :
    (stateRow r h x t k).age.on + 1 < s.U-1 := by
  have q := pitch_distanceOn (s:=s) (i:=i) (n:=s.Q-2)
    row.2.1 (by omega) k on (by omega) (by omega)
  omega

end
end Gacs.Paper.Frontier
