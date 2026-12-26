module

public import Gacs.Paper.S17.TipBand
public import Finish.RowOn
public import Finish.On.TipReserve

/-! CLAUDE_1, 23 December 2026. TipBand with the clocks read in the present window. -/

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

structure TipBandOn (j : Stage p d) (x : ℤ) (i m : ℕ) (t : Time) : Prop where
  life : ∀ k, tipIn j.s i m k → member j.A (Nineteen.place j.s x k) t
  atPitch : ∀ k, tipIn j.s i m k → Twelve.index (stateRow j.r j.h x t k).toHead = k
  paid : ∀ k, tipIn j.s i m k → roomFor j.s m (stateRow j.r j.h x t k).age.on
  edge : ∀ k, tipIn j.s i m k → tipIn j.s i m (k+1) →
    siblings (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) true
  quiet : ∀ k, tipIn j.s i m k → serene (stateRow j.r j.h x t k)

theorem TipBandOn.starts {l : ℕ} (c : Core j.s i)
    (row : rowOn j.r j.h x t) (young : j.belowAtOn x i t) :
    j.TipBandOn x l 500000000 t :=
  ⟨fun k h => (row.2.2 k h.1).2, fun k h => row.1.2 k h.1,
    fun _ h => initial_reserveOn c row young h.1,fun k _ h => row.1.1.2 k h.1,
    fun k h => (row.2.2 k h.1).1.2⟩

theorem TipBandOn.pair (q : j.TipBandOn x i m t) (k : ℕ) (l : tipIn j.s i m k)
    (r : tipIn j.s i m (k+1)) :
    commonOn (stateRow j.r j.h x t k) (stateRow j.r j.h x t (k+1)) := by
  refine common_on ?_ (q.paid _ l).early (q.paid _ r).early
  rcases (q.edge _ l r).2.2.1 with h|h
  · exact .inl h.1
  exact .inr h.crossing

theorem TipBandOn.sub {n : ℕ} (q : j.TipBandOn x i m t) (l : n ≤ m) :
    j.TipBandOn x i n t := by
  refine ⟨fun k h => q.life k (h.relax l),fun k h => q.atPitch k (h.relax l),?_,
    fun k u v => q.edge k (u.relax l) (v.relax l),fun k h => q.quiet k (h.relax l)⟩
  intro k h
  have w := q.paid k (h.relax l)
  unfold roomFor at *
  omega

end Stage

end
end Gacs.Paper.Frontier
