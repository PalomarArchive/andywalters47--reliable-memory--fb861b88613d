module

public import Cont.ExtinctF

/-! **The lifetime of the arms.** The results for the strip of pitches `spot j o D k`, k = 0..Q+1, of the stage j, in the
window of dates `date a 0 .. date a N`. `onAt j o D a m n` says that at date n an arm cell of direction D stands at pitch m
with its address m steps beyond the end of the root row. One age costs 132 upper dwells, one pitch 66, and each pitch
pays once 670 dwells for a neighbour at the last age which holds a cell of age zero: `due Q A m = 132A+66m+670·min(A+m-1,Q)+2`.

`Ext.Site` has the same three fields as `Site` of `Mine/Arms`; it is repeated in `Mine/ExtinctD` because of the memory
limit of the check. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth.Ext
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15 Control
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x o : ℤ} {a N n m r B0 : ℕ} {D : Bool}

/-- **The ages climb, from a base.** -/
theorem climbs_from (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N)
    (base : ∀ m n, n ≤ N → onAt j o D a m n → B0 ≤ ageAt j o D a m n)
    (root : ∀ A n, B0+A < j.s.U → due j.s.Q A 0*highN j.s ≤ n → n ≤ N → rootAt j o D a n → B0+A ≤ ageAt j o D a 0 n) :
    ∀ A, B0+A+1 < j.s.U → ∀ m, 1 ≤ m → m ≤ j.s.Q → ∀ n, due j.s.Q A m*highN j.s ≤ n → n ≤ N → onAt j o D a m n →
      B0+A ≤ ageAt j o D a m n :=
  (strip sites).climbs base root

/-- **No arm cell is left, from a base.** -/
theorem extinct_from (sites : ∀ k : ℕ, k ≤ j.s.Q+1 → Site j (spot j o D (k:ℤ)) a N)
    (base : ∀ m n, n ≤ N → onAt j o D a m n → B0 ≤ ageAt j o D a m n)
    (root : ∀ A n, B0+A < j.s.U → due j.s.Q A 0*highN j.s ≤ n → n ≤ N → rootAt j o D a n → B0+A ≤ ageAt j o D a 0 n)
    (BU : B0 < j.s.U) (m1 : 1 ≤ m) (mQ : m ≤ j.s.Q)
    (late : due j.s.Q (j.s.U-1-B0) j.s.Q*highN j.s+264*(j.s.Q*highN j.s)+267*highN j.s ≤ n) (nN : n ≤ N) : ¬onAt j o D a m n :=
  (strip sites).extinct base root BU m1 mQ late nN

theorem shift_date (a r n : ℕ) : date (a+r) n = date a (r+n) := by
  unfold date
  rw [Nat.add_assoc]

/-- A later window of the same site. -/
theorem Site.shift (S : Site j x a N) (rN : r ≤ N) : Site j x (a+r) (N-r) := by
  refine ⟨S.fund,S.warm.trans (Nat.le_add_right _ _),fun y hy v lo hi => S.tests y hy v ?_ ?_⟩
  · exact (date_le.mpr (Nat.zero_le r)).trans ((shift_date a r 0).symm.le.trans lo)
  · rw [shift_date,Nat.add_sub_cancel' rN] at hi
    exact hi

end
end Gacs.Paper.SteadyBirth.Ext
