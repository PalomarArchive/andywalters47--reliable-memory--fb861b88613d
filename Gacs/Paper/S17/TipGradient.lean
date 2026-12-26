module

public import Gacs.Paper.S17.WetDuration
public import Gacs.Paper.S17.EndClock

/-! §17.2 → Relight. The two outer ages suffice to exclude a residual Finish cut. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- The two actual ends, indexed by pitch. -/
def outer (s : Level) (k : ℕ) := k=0 ∨ k+1=s.Q

/-- Going inward, straddling the cut drops the age to zero,
so even across that cut it increases by at most one. -/
theorem inward_bound {s : Level} {u v : Cell s} {r : Bool} (q : siblings u v r)
    (nearer : Thirteen.ahead v u) : v.age.val ≤ u.age.val + 1 := by
  rcases q.2.2.1 with h|h
  · rcases h.1 with h|h
    · exact False.elim (lt_asymm h.1 nearer)
    exact h.2.2
  rcases h.crossing with h|h
  · exact False.elim (lt_asymm h.1 nearer)
  exact h.2.1.le.trans (Nat.zero_le _)

/-- Charge an age on the left half to the left end. -/
theorem left_age {s : Level} {f : ℕ → Cell s}
    (dom : domain true f s.Q) (atPitch : ∀ i < s.Q, (f i).addr.val = i)
    (k : ℕ) (left : k ≤ s.Q/2) (on : k < s.Q) :
    (f k).age.val ≤ (f 0).age.val+k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have p := Nat.lt_of_succ_lt on
    have close : Thirteen.ahead (f (k+1)) (f k) := by
      unfold Thirteen.ahead centerDist center
      rw [atPitch k p,atPitch (k+1) on,abs_eq_max_neg,abs_eq_max_neg]
      omega
    exact (inward_bound (dom.2 k on) close).trans
      (Nat.succ_le_succ (ih (by omega) p))

/-- Symmetric charge toward the right end, including odd lengths. -/
theorem right_age {s : Level} {f : ℕ → Cell s}
    (dom : domain true f s.Q) (atPitch : ∀ i < s.Q, (f i).addr.val = i)
    (k : ℕ) (right : s.Q/2 ≤ k) (on : k < s.Q) :
    (f k).age.val ≤ (f (s.Q-1)).age.val+(s.Q-1-k) := by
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
    exact (inward_bound (Thirteen.swap _ _ _ (dom.2 k p)) close).trans
      (Nat.succ_le_succ (ih (k+1) (by omega) p (by omega)))

/-- Two low exterior readings force an ordinary full period,
even if an arbitrary split was initially permitted internally. -/
theorem single_by_ends {s : Level} {f : ℕ → Cell s}
    (dom : domain true f s.Q) (atPitch : ∀ i < s.Q, (f i).addr.val = i)
    (ends : ∀ i < s.Q, outer s i → (f i).age.val+s.Q/2+1 < s.U) :
    onePeriod true f s.Q := by
  have bound (k : ℕ) (on : k < s.Q) : (f k).age.val < s.U-1 := by
    rcases le_total k (s.Q/2) with before|after
    · have l := ends 0 (by omega) (Or.inl rfl)
      have q := left_age dom atPitch k before on
      omega
    have r := ends (s.Q-1) (by omega) (Or.inr (by omega))
    have q := right_age dom atPitch k after on
    omega
  refine ⟨dom,?_⟩
  intro k on
  rcases (dom.2 k on).2.2.1 with h|h
  · exact h.1
  rcases h.crossing with u|v
  · exact False.elim ((bound _ on).ne u.2.2)
  exact False.elim ((bound k (Nat.lt_of_succ_lt on)).ne v.2.2)

end Stage

end
end Gacs.Paper.Frontier
