module

public import Gacs.Paper.Time19.BirthGoal

/-! An actual Germ-grow wish must have come from a positive-size
germ. The activation case may copy its size before a new report. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Lift21
open scoped Classical Control
noncomputable section

open Control
variable {s : Level} {i : Ten.Input (Control.S s)} {d : D s}

def bid (i : Ten.Input (Control.S s)) :=
  ∃ b, i.adjacent b = true ∧ (i.side b).2.kind = .germ ∧
    (i.side b).2.repair.wish (!b) = .germ

theorem wakeSize {e : Edit s} (h : Wake i e)
    (a : firstRead i.center.2) (k : e.kind = .germ) :
    0 < e.core.val.size.val ∨ bid i := by
  cases h with
  | start => exact .inl (show 0 < 1 by decide)
  | hold => exact False.elim (Kind.noConfusion (a.1.symm.trans k))
  | gone => exact False.elim (Kind.noConfusion (show Kind.vac = .germ from k))
  | member => exact False.elim (Kind.noConfusion (show Kind.member = .germ from k))
  | expand b m _ _ q side _ _ =>
    rcases q with ⟨_,g⟩|⟨t,_,q⟩
    · exact .inr ⟨b,side,g.1,g.2.1⟩
    exact False.elim (a.2.2 b t q.2)

theorem fromWake (h : Follows i d) (a : firstRead i.center.2) :
    (d.kind = .germ ∧ 0 < d.sprout.size.val) ∨ bid i := by
  have k := instant a
  have on : d.kind = .germ := h.kind.trans k
  rcases wakeSize (change_latent _ h.clean a.1) a k with g|g
  · have old : ¬i.center.2.kind.live := fun e => e.2 a.1
    refine .inl ⟨on,?_⟩
    change 0 < d.repair.toCell.size.val
    rw [h.activation old (by simp [on])]
    exact g
  exact .inr g

theorem fromBid (h : Follows i d) (k : d.kind = .germ) {b : Bool}
    (q : d.repair.wish b = .germ) :
    i.center.2.kind = .germ ∧ 0 < i.center.2.sprout.size.val := by
  have yes := h.germWants k b q
  have dist := yes.2.2.2.2.2.2.2.2.1
  have nonnegative : 0 ≤ centerDist i.center.2.sprout.toCell := abs_nonneg _
  exact ⟨yes.1,by exact_mod_cast nonnegative.trans_lt dist⟩

end
end Gacs.Paper.Frontier.Time19.Chase
