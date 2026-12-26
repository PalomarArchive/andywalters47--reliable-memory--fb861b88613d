module

public import Gacs.Paper.Lift21.ScoredProof
public import Gacs.Paper.S20.Route

/-! §21.11. Allow the original positive rank or a bounded tagged rank. All four real choices and physical clocks remain mandatory. -/

@[expose] public section

namespace Gacs.Paper.Lift21
open MeasureTheory Eleven SelfOrg
open scoped Classical ENNReal
noncomputable section

structure ScoredDevelopment {b : Bottom} {c : ℝ} (m : Trial b c) (u : Orbit b)
    (F : ∀ k, Fields u k) : Prop where
  pursue : ∀ k y, ∃ p : Plan m u k y, Nonempty (ScoredPursuit m u k y (F k) (pending m u k y) p)
  advance : ∀ k y w, LocalInput m u k y w → arrived u w k y → oneBody u w k y
  origins : ∀ k y w, LocalInput m u k y w → arrived u w k y → Attributed m u w k y

def ScoredTargetGoal : Prop :=
  (∀ d : ℝ, 1 < d →
    ∃ g : Bottom, Margins d g.plan ∧ ∃ u : Nineteen.Scheme g,
      ∃ s : Twenty.Hardware u, Twenty.Uniform u s ∧
        ∀ t : Trial g d, Twenty.Physical u s t ∧ LocalTransport (Nineteen.scheme u) t ∧
          ScoredDevelopment t (Nineteen.scheme u) s.germ) →
    SelfOrg.WideTarget

end
end Gacs.Paper.Lift21

