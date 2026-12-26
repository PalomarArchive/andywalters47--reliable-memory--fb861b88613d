module

public import Gacs.Paper.Frontier.DuetAcross

@[expose] public section

namespace Gacs.Paper.Frontier.Stage
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k n l : ℕ} {a b c t v u : Time}

/-- Only sibling bonds are used to drain a stale freeze pulse. -/
theorem Across.sideBond (g : j.Across x i m t) (z : inside j.s i m)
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


theorem acrossReady (z : inside j.s i Twelve.reach) (safe : j.cleanStrip x i Twelve.reach a b)
    (order : a ≤ b) (run : ∀ t ∈ Set.Icc a b, j.Across x i Twelve.reach t) :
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


theorem afterPin (late : a+2817*j.s.high < b) : j.pinTime a Twelve.reach ≤ b := by
  refine le_trans ?_ late.le
  change a+(((21:ℕ):Time)*tau (128+1) j.s.high+((42:ℕ):Time)*tau 1 j.s.high) ≤ _
  apply add_le_add le_rfl
  calc
    _ = 2814*j.s.high := by unfold tau; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) zero_le

end
end Gacs.Paper.Frontier.Stage

