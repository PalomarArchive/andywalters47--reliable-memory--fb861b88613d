module

public import Finish.On.PatchRow
public import Gacs.Paper.S17.PatchThaw

/-! CLAUDE_1, 23 December 2026. §17.2. The strip lemma of PatchThaw with the clocks
read in the present window. -/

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

theorem StripOn.sideBond (g : j.StripOn x i m t) (z : inside j.s i m)
    (r : Bool) (l : k < m) :
    Gap15.neighborsAt j.A (Nineteen.place j.s x (pitchSide i r k)) r t := by
  unfold Gap15.neighborsAt
  rw [pitchSide.reach z r l]
  have left : around i m (pitchSide i r k) := pitchSide.around_center _ l.le
  have right : around i m (pitchSide i r (k+1)) := pitchSide.around_center _ l
  cases r
  · have h := z.1
    simp only [pitchSide,Bool.false_eq_true,ite_false] at left right ⊢
    rw [show i-k=i-(k+1)+1 by omega] at left ⊢
    exact Thirteen.swap _ _ _ (g.edge _ right left)
  exact g.edge _ left right

/-- A 21-pitch sound interval on either side exhausts any initial
blocking pulse. No assumption on the damaged remainder of the colony. -/
theorem patch_readyOn (z : inside j.s i Twelve.reach) (safe : j.cleanStrip x i Twelve.reach a b)
    (order : a ≤ b) (run : ∀ t ∈ Set.Icc a b, j.StripOn x i Twelve.reach t) :
    MemberRun j.A (Nineteen.place j.s x i) a b ∧
      ∀ t ∈ Set.Ico (j.pinTime a Twelve.reach) b,
        (j.A.F (j.h (Nineteen.place j.s x i) t)).frozen.val = 0 := by
  have every (k : ℕ) (l : around i Twelve.reach k) : MemberRun j.A (Nineteen.place j.s x k) a b :=
    ⟨j.ground,order,fun t h => (run t h).life k l,safe k l⟩
  refine ⟨every i ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,?_⟩
  intro t stamp
  have freed (r : Bool) :
      ¬shortPin r Twelve.reach (j.A.F (j.h (Nineteen.place j.s x i) t)).frozen := by
    have no := j.rear_empty (r:=r) (fun k => Nineteen.place j.s x (pitchSide i r k))
      stamp.1 (fun k l => (every _ (pitchSide.around_center r l.le)).during le_rfl
        (le_self_add.trans stamp.1) stamp.2.le)
      (fun _ l => pitchSide.reach z r l)
      (fun k l w q => (run w ⟨q.1,q.2.trans stamp.2.le⟩).sideBond z r l)
    simpa only [pitchSide, Nat.sub_zero,Nat.add_zero,ite_self] using no
  exact Stage.thaw (freed false) (freed true)

end Stage

end
end Gacs.Paper.Frontier
