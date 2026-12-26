module

public import Gacs.Paper.S17.PatchRow
public import Finish.RowOn

/-! CLAUDE_1, 23 December 2026. PatchRow with the clocks read in the present window. -/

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

/-- Common-period adjacency on this restricted row. There is
no assumption about the pulse or the March counters. -/
structure StripOn (j : Stage p d) (x : ℤ) (i m : ℕ) (t : Time) : Prop where
  life : ∀ k, around i m k → member j.A (Nineteen.place j.s x k) t
  edge : ∀ k, around i m k → around i m (k+1) →
    siblings (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) true
  pair : ∀ k, around i m k → around i m (k+1) →
    commonOn (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1))
  quiet : ∀ k, around i m k → serene (stateRow j.r j.h x t k)

theorem whole_stripOn (z : inside j.s i m) (g : rowOn j.r j.h x t) : j.StripOn x i m t := by
  have tag (k : ℕ) (w : around i m k) : k < j.s.Q :=
    Nat.lt_of_succ_lt (around.inner z w).2
  exact ⟨fun k h => (g.2.2 k (tag _ h)).2,
    fun k _ h => g.1.1.2 k (tag _ h),fun k _ h => g.2.1.2 k (tag _ h),fun k h => (g.2.2 k (tag _ h)).1.2⟩

theorem StripOn.shrink {n : ℕ} (z : j.StripOn x i m t) (e : n ≤ m) :
    j.StripOn x i n t :=
  ⟨fun k h => z.life k (h.weaken e),fun k l r => z.edge k (l.weaken e) (r.weaken e),
    fun k l r => z.pair k (l.weaken e) (r.weaken e),fun k h => z.quiet k (h.weaken e)⟩

end Stage

end
end Gacs.Paper.Frontier
