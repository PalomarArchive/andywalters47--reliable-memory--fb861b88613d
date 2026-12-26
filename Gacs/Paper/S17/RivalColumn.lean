module

public import Gacs.Paper.S17.ApertureRival

/-! §17.2. The held exterior also pays the third pitch in a rival search. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
/-- Interior Watch and the held exterior place any actual
member in the surveyed strip, with no deduction for the
depth of a possible activation. This includes the third
pitch consulted through an off-grid blocker. -/
theorem donor_column {I : Set ℤ} {o : ℤ} {c : Time}
    (w : Seventeen.Fence j.fields I o 45 a c b)
    (held : Seventeen.Fence.border j.A I o 45 c b)
    (loc : Seventeen.around j.A I 45 x)
    (late : c+5632*j.s.high ≤ t) (stop : t ≤ b)
    (mem : member j.A x t) :
    x = o + (j.A.F (j.h x t)).addr.val * j.M.B := by
  have live : (atCell j.A ⟨x,t⟩).kind.live := by
    rw [show (atCell j.A ⟨x,t⟩).kind = .member from mem]
    trivial
  have date := w.warm.le.trans (le_self_add.trans late)
  have legal := w.toScan.head_ok (w.scans _ loc _ ⟨le_self_add.trans date,stop⟩)
    (le_add_self.trans date) live
  have placed : Fifteen.baseAt j.A ⟨x,t⟩ = o := by
    refine ((Twelve.placed x _ legal).1 mem).symm.trans ?_
    by_cases inside : x ∈ I
    · exact w.cleared (.inr held) (actualPurge j) inside late stop live (.inl mem)
    by_contra fail
    exact held _ loc inside t ⟨le_self_add.trans late,stop⟩ ⟨live,fail⟩
  change x-(j.A.F (j.h x t)).addr.val*j.s.B = o at placed
  exact sub_eq_iff_eq_add.mp placed
end Stage

end
end Gacs.Paper.Frontier
