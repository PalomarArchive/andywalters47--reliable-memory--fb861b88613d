module

public import Gacs.Paper.S17.TipGradient
public import Finish.RowOn

/-! CLAUDE_1, 23 December 2026. TipGradient with the clocks read in the present window. -/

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

/-- Going inward, straddling the cut drops the age to zero,
so even across that cut it increases by at most one. -/
theorem inward_boundOn {s : Level} {u v : Cell s} {r : Bool} (q : siblings u v r)
    (nearer : Thirteen.ahead v u) : v.age.on ≤ u.age.on + 1 := by
  refine inward_on ?_ nearer
  rcases q.2.2.1 with h|h
  · exact .inl h.1
  exact .inr h.crossing

/-- Charge an age on the left half to the left end. -/
theorem left_ageOn {s : Level} {f : ℕ → Cell s}
    (dom : domain true f s.Q) (atPitch : ∀ i < s.Q, (f i).addr.val = i)
    (k : ℕ) (left : k ≤ s.Q/2) (on : k < s.Q) :
    (f k).age.on ≤ (f 0).age.on+k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have p := Nat.lt_of_succ_lt on
    have close : Thirteen.ahead (f (k+1)) (f k) := by
      unfold Thirteen.ahead centerDist center
      rw [atPitch k p,atPitch (k+1) on,abs_eq_max_neg,abs_eq_max_neg]
      omega
    exact (inward_boundOn (dom.2 k on) close).trans
      (Nat.succ_le_succ (ih (by omega) p))

/-- Symmetric charge toward the right end, including odd lengths. -/
theorem right_ageOn {s : Level} {f : ℕ → Cell s}
    (dom : domain true f s.Q) (atPitch : ∀ i < s.Q, (f i).addr.val = i)
    (k : ℕ) (right : s.Q/2 ≤ k) (on : k < s.Q) :
    (f k).age.on ≤ (f (s.Q-1)).age.on+(s.Q-1-k) := by
  generalize eq : s.Q-1-k = n
  induction n generalizing k with
  | zero =>
    rw [show k=s.Q-1 by omega]
    exact le_rfl
  | succ n ih =>
    have p : k+1<s.Q := by omega
    have close : Thirteen.ahead (f k) (f (k+1)) := by
      unfold Thirteen.ahead centerDist center
      rw [atPitch k on,atPitch (k+1) p,abs_eq_max_neg,abs_eq_max_neg]
      omega
    exact (inward_boundOn (Thirteen.swap _ _ _ (dom.2 k p)) close).trans
      (Nat.succ_le_succ (ih (k+1) (by omega) p (by omega)))

/-- Two low exterior readings force an ordinary full period,
even if an arbitrary split was initially permitted internally. -/
theorem single_by_endsOn {s : Level} {f : ℕ → Cell s}
    (dom : domain true f s.Q) (atPitch : ∀ i < s.Q, (f i).addr.val = i)
    (ends : ∀ i < s.Q, outer s i → (f i).age.on+s.Q/2+1 < s.U) :
    onePeriodOn true f s.Q := by
  have bound (k : ℕ) (on : k < s.Q) : (f k).age.on < s.U-1 := by
    rcases le_total k (s.Q/2) with before|after
    · have l := ends 0 (by omega) (Or.inl rfl)
      have q := left_ageOn dom atPitch k before on
      omega
    have r := ends (s.Q-1) (by omega) (Or.inr (by omega))
    have q := right_ageOn dom atPitch k after on
    omega
  refine ⟨dom,?_⟩
  intro k on
  refine common_on ?_ (bound k (Nat.lt_of_succ_lt on)) (bound _ on)
  rcases (dom.2 k on).2.2.1 with h|h
  · exact .inl h.1
  exact .inr h.crossing

end Stage

end
end Gacs.Paper.Frontier
