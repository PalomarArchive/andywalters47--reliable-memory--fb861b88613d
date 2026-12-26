module

public import Cont.Afterhit
public import Cont.Kin

/-! **A class of claims in a real row.** The class is closed under links and under time, and a member which retires is not in it. Then no
donor of the class has a retired center behind it, and the cells of the class are a lawful row (`Kin.part`). So few cells of the class
die out, whatever the other cells do. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {z k : ℤ} {a N n m u w s : ℕ} {dir : Bool} {c : ℕ → ℤ → Prop}

/-- What a class of claims needs, from the date s on. -/
structure Hue (j : Stage p d) (z : ℤ) (a N : ℕ) (c : ℕ → ℤ → Prop) (s : ℕ) : Prop where
  link : ∀ {n k}, s ≤ n → n ≤ N → touch j z a n k → (c n k ↔ c n (k+1))
  keep : ∀ {n k}, s ≤ n → n < N → claim j z k (date a n) → claim j z k (date a (n+1)) → (c n k ↔ c (n+1) k)
  off : ∀ {n k}, s ≤ n → n ≤ N → retires j z k (date a n) → ¬c n k

theorem Hue.run (C : Hue j z a N c s) (sm : s ≤ m) (mn : m ≤ n) (nN : n ≤ N) (all : ∀ q, m ≤ q → q ≤ n → claim j z k (date a q)) :
    c m k ↔ c n k := by
  induction n, mn using Nat.le_induction with
  | base => exact Iff.rfl
  | succ n mn ih =>
    exact (ih (by omega) fun q x y => all q x (by omega)).trans
      (C.keep (by omega) (by omega) (all n mn (by omega)) (all (n+1) (by omega) le_rfl))

end
end Gacs.Paper.SteadyBirth
