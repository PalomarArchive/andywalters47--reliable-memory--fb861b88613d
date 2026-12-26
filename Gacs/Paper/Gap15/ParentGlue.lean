module

public import Gacs.Paper.Gap15.Backward
public import Gacs.Paper.S17.Pending
public import Gacs.Paper.S17.DieBudget

/-! G → §15.17. Exclude a short loss of the real parent link while both endpoints remain members. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal
noncomputable section

namespace Stage
variable {p : Design} {d : ℝ} (j : Stage p d) {x y : ℤ} {r : Bool} {a b u v t : Time} {i k : ℕ}

open Seventeen.Locus Gap15
variable {o : ℤ}

/-- Use the exact ordered-pair argument in either orientation,
without choosing a colony boundary or a seam index. -/
theorem intact_at (fund : Gap15.funded j.s)
    (left : MemberRun j.A x a b) (right : MemberRun j.A (Gap15.near j.A x r) a b)
    (start : j.contact x r a)
    (l : j.outstanding x r a b) (h : j.outstanding (Gap15.near j.A x r) (!r) a b) :
    j.contact x r b := by
  let y := Gap15.near j.A x r
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite x y left.first
  have start' : siblings (j.markAt x (g.date 0)).toCell (j.markAt y (g.date 0)).toCell r := by
    rw [g.first]
    exact start
  have opposite := swap _ _ r start
  let α : ℤ := (j.markAt x (g.date 0)).age.val
  have l₀ : represents (j.markAt x (g.date 0)).toCell α := by simp [α,represents]
  have r₀ := project l₀ (j.markAt y (g.date 0)).toCell
  have old := j.checked_at g (r:=r) rfl fund left right l j.retained start.2.2.2.1
  have rev := j.checked_at g.swap (r:=!r) (back_site _ _ _) fund right left h j.retained (Eq.symm start.2.2.2.1)
  have match₁ (k) (c : k ≤ g.n) := j.matches_at g fund left right j.retained j.retained start c
  have match₂ (k) (c : k ≤ g.n) := j.matches_at g.swap fund right left j.retained j.retained opposite c
  have px := old.readout match₁ l₀ r₀
  have py := rev.readout match₂ r₀ l₀
  have short := abs_le.mp (sibling_offset start')
  have size := long_age (p.lev j.n)
  have first := joined_height (match₁ 0 (Nat.zero_le _)) l₀ r₀
    (by omega) (by omega) start'
  have final := preserved px py first le_rfl
  rw [g.last] at final
  exact final

/-- A grant handles both pending observations automatically. -/
theorem parent_glue (fund : Gap15.funded j.s)
    (left : MemberRun j.A x a b) (right : MemberRun j.A (Gap15.near j.A x r) a b)
    (grant : AtGrant j.A x a r) (sw : switch j.A.h x a) :
    j.contact x r b :=
  j.intact_at fund left right grant.joint (j.after_birth sw) (j.after_donation grant right)

end Stage
end
end Gacs.Paper.Frontier
