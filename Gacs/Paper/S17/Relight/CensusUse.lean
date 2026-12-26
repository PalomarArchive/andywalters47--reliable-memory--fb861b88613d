module

public import Gacs.Paper.S17.Relight.CensusReach
public import Finish.RowOn
public import Finish.On.PatchCall
public import Finish.On.PatchExtend
public import Finish.On.PatchHeight
public import Finish.On.PatchRow
public import Finish.On.PatchSite
public import Finish.On.ReserveClock
public import Finish.On.TipBand
public import Finish.On.TipGradient
public import Finish.On.TipPorts
public import Finish.On.TipReserve
public import Finish.On.TipStep
public import Finish.On.WholeAge
public import Finish.On.WholeCall
public import Finish.On.WholeJoint
public import Finish.On.WholePort
public import Finish.On.WholeRead

/-! §17.2. A quantitative early-loss criterion at the actual clock consumer. -/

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

namespace RecoveryWindow
variable {e : j.RecoveryWindow}



namespace Spread
variable {u w z : Time} {dir : Bool} {n : ℕ}


/-- The two old tips retain their real clock reserve. No history
of the other positions is needed, including the two beside the scar. -/
def clipped (e : j.RecoveryWindow) (v a : Time) :=
  ∃ k < j.s.Q, outer j.s k ∧ (e.scar k ∨ early e v a k)

theorem paidTips (q : e.Urgent i v a b) (f : funded j.s)
    (bill : ¬clipped e v a) (after : ¬late e v) : tipBudget e (finish j (start j v) 17) := by
  intro t h k on end₀ _
  have clear : ¬e.scar k := fun z => bill ⟨k,on,end₀,.inl z⟩
  obtain ⟨old,seed⟩ := survivor q f on clear (v:=v)
    (fun z => bill ⟨k,on,end₀,.inr z⟩)
  have time : t ≤ v+60000000*j.s.high := h.2.le.trans (deadline j v)
  have run : MemberRun j.A (Nineteen.place j.s e.y k) a t := by
    have at' : start j v ≤ t := le_self_add.trans (le_self_add.trans (le_self_add.trans h.1))
    refine ⟨j.ground,old.first.trans at',?_,fun _ c =>
      q.tested on clear c.1 (c.2.trans (time.trans q.room.le))⟩
    intro w c
    rcases le_total w (start j v) with pre|post
    · exact old.live w ⟨c.1,pre⟩
    exact afterLoss after k on _ ⟨le_rfl,begin_before j v⟩ seed _ ⟨post,c.2.trans h.2.le⟩
  have margin := q.tip_bound f end₀ on run time
  have size := q.core.size
  omega

theorem lastTips (q : e.Urgent i v a b) (f : funded j.s)
    (bill : ¬exposure e v a) : tipBudget e (finish j (start j v) 17) :=
  paidTips q f (fun h => bill (.inl h)) (fun h => bill (.inr (.inr h)))

/-- Thirteen early losses per 35-pitch interval are affordable.
The charged loss after clearance is only of a correctly addressed
member. The original two-dwell observation is the conclusion. -/
theorem census : CensusGoal := by
  intro p d j e i v a b q f init big hit bill
  exact reached (n:=17) (u:=v+45490*j.s.high) q f init big rfl
    (deadline j v) (density q f hit bill) (holding bill) (lastTips q f bill)

end Spread
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
