module

public import Gacs.Paper.Frontier.OpeningCut

/-! Changing the auxiliary interval cannot cost the ancestry
proof any previously allowed trace. Its copy steps, boundary
steps, maturation cost and dates are preserved exactly. A local
colour witness may move to another lower site of the same
colour, which §21.7's localRoot explicitly permits. -/

@[expose] public section

namespace Gacs.Paper.Frontier.OpeningCut
open MeasureTheory Eleven SelfOrg Twelve Thirteen Nineteen Twenty Lift21
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {δ : ℝ} (r : Rise p δ)

theorem relocate (big : 2*SelfOrg.cost ≤ p.plan.R) {z : Cut} (ok : proper r z)
    {k : ℕ} {v : ℤ} {t : Time} {d : Paint} (old : origin r z k v t d) :
    origin r (padded r) k v t d := by
  unfold origin at *
  induction old with
  | localRoot begin site read letter same =>
    have past : recent p.plan r.n (start p.plan r.n) (start p.plan r.n) := by
      have hi := (scales_pos p.plan.large r.n).2.2
      exact ⟨le_rfl,lt_add_of_pos_right _ (by positivity)⟩
    have old := (ok.2 _ site).1.2.2 _ _ _ read past letter
    obtain ⟨y,c,clean,across,seen,good⟩ := ink r big _ (ready r)
    exact .localRoot begin clean across seen (good.trans (old.symm.trans same))
  | boundary begin edge entry => exact .boundary begin edge entry
  | conflict begin width base increase mature =>
    exact .conflict begin width (base.trans (ok.1.trans (padded_width r).ge)) increase mature
  | copy _ seen step near same ih => exact .copy ih seen step near same

theorem fixed : CutGoal := by
  intro g r
  exact ⟨padded r,ready r,fun _ ok _ _ _ _ => relocate r (Assembly.receiver.large g) ok⟩

end
end Gacs.Paper.Frontier.OpeningCut
