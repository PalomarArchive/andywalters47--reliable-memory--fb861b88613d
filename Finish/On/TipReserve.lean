module

public import Gacs.Paper.S17.TipReserve
public import Finish.RowOn
public import Finish.On.WholeRead
public import Finish.On.TipGradient

/-! CLAUDE_1, 23 December 2026. TipReserve with the clocks read in the present window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- On a single period every age falls weakly while moving away
from the central pitch. This gives a sharper estimate at the tips
than paying one age per outward site. -/
theorem middle_highestOn {s : Level} {f : ℕ → Cell s} (g : onePeriodOn true f s.Q)
    (atPitch : ∀ i < s.Q, (f i).addr.val = i) (k : ℕ) (on : k < s.Q) :
    (f k).age.on ≤ (f (s.Q/2)).age.on := by
  have toward (l : ℕ) (h : l+1<s.Q) :
      (l < s.Q/2 → (f l).age.on ≤ (f (l+1)).age.on) ∧
      (s.Q/2 ≤ l → (f (l+1)).age.on ≤ (f l).age.on) := by
    have q := g.2 l h
    unfold commonOn Thirteen.ahead centerDist center layerOn at q
    rw [atPitch l (by omega),atPitch (l+1) h] at q
    simp only [abs_eq_max_neg] at q
    omega
  rcases le_total k (s.Q/2) with w|w
  · generalize eq : s.Q/2-k = n
    induction n generalizing k with
    | zero => rw [show k=s.Q/2 by omega]
    | succ n ih =>
      have l : k+1<s.Q := by omega
      exact ((toward k l).1 (by omega)).trans (ih _ l (by omega) (by omega))
  induction k with
  | zero =>
    rw [show s.Q/2=0 by omega]
  | succ k ih =>
    rcases lt_or_ge k (s.Q/2) with l|l
    · rw [show s.Q/2=k+1 by omega]
    exact ((toward k on).2 l).trans (ih (by omega) l)

/-- Every ordinary addressed pitch, especially either outer
endpoint, starts with more than the whole drift budget in reserve. -/
theorem initial_reserveOn (c : Core j.s i) (row : rowOn j.r j.h x t)
    (young : j.belowAtOn x i t) (on : k < j.s.Q) :
    (stateRow j.r j.h x t k).age.on + 500000000 + j.s.Q/2 + 1 < j.s.U := by
  have sz := c.size
  have loc (n : ℕ) (h : n < j.s.Q) : (stateRow j.r j.h x t n).addr.val = n := by
    have it := row.1.2 n h
    have inner := (j.registered (x:=Nineteen.place j.s x n) (u:=t) (row.2.2 n h).2).2
    unfold Twelve.index at it
    exact (Int.emod_eq_of_lt inner.1 inner.2).symm.trans it
  have top := middle_highestOn (s:=j.s) row.2.1 loc k on
  have mid := pitch_distanceOn row.2.1 (Nat.lt_of_succ_lt c.inner.2) _
    (show j.s.Q/2 < j.s.Q by omega) c.left c.right
  unfold belowAtOn at young
  omega

end Stage

end
end Gacs.Paper.Frontier
