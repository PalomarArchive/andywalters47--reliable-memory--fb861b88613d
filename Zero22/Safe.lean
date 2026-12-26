module

public import Zero22.Timer
public import Zero22.ColdRim
public import Mine.FrameFlank
public import Mine.WideMouth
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

/-! Fresh physical timers and zero load keep each exterior member clear.
The proof also covers a calendar date before the landing. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
    {i k : ℕ} {x : ℤ} {v a b t X u : Time}

/-- Every physical read ending after X gets its actual zero load, even
if it began just before X. The timer is still above the quick cutoff. -/
theorem unmarked_zero (run : MemberRun j.A x X u)
    (span : u ≤ X+((1549000:ℕ):Time)*j.s.high)
    (load : (j.fields.repair (j.h x X)).healing.val = 0)
    (old : (j.fields.repair (j.h x X)).decaying = false)
    (timer : j.fields.delay (j.h x X) = loaded markDelay)
    (dry : ∀ w ∈ Set.Icc X u, ¬((j.fields.repair (j.h x w)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h x w)).age.val)) :
    (j.fields.repair (j.h x u)).decaying = false := by
  have zero (w) (hw : w ∈ Set.Icc X u) : (j.fields.repair (j.h x w)).healing.val = 0 := by
    have down := (run.until hw.1 hw.2).falls j.clearClock
    change (j.fields.repair (j.h x w)).healing.val ≤ (j.fields.repair (j.h x X)).healing.val at down
    omega
  refine refill_second run span (fun w hw => ?_) old timer dry ?_
  · rw [zero w hw]
    decide
  intro s z hit when₀ _ quick
  have clear : (j.fields.repair (j.h x s)).healing.val = 0 := by
    rcases le_total X s with later|early
    · exact zero s ⟨later,hit.before.le.trans when₀.2⟩
    have same : j.h x X = j.h x s := hit.held X early when₀.1
    rw [←same]
    exact load
  rcases quick.2 with pos|low
  · change 0 < (j.fields.repair (j.h x s)).healing.val at pos
    omega
  exact (protected_read run span timer hit when₀).not_ge low

/-- Extend a surviving pitch back to its settled calendar date.
Before landing, the actual settled row pays both the tests and ages.
After landing, the only age fact used is the retirement exclusion. -/
theorem Urgent.clear_flank (q : e.Urgent i v a b) (f : funded j.s)
    (c : Calendar e v b X) (wide : 900000000000 ≤ j.s.Q)
    (on : k < j.s.Q) (free : ¬e.scar k)
    (run : MemberRun j.A (Nineteen.place j.s e.y k) a u)
    (Xu : X ≤ u) (bound : u ≤ v+1529000*j.s.high) :
    (j.fields.repair (j.h (Nineteen.place j.s e.y k) u)).decaying = false := by
  let y := Nineteen.place j.s e.y k
  have short : u ≤ v+60000000*j.s.high := bound.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have span : u ≤ X+((1549000:ℕ):Time)*j.s.high := by
    have close := c.close
    rw [← NNReal.coe_le_coe] at bound close ⊢
    push_cast at *
    linarith only [bound,close,j.s.high.coe_nonneg]
  have all (w) (hw : w ∈ Set.Icc X u) :
      member j.A y w ∧ guard j.M j.h y w true ∧
      ¬((j.fields.repair (j.h y w)).doomed = true ∧
        j.s.U-2*j.s.Q < (j.fields.repair (j.h y w)).age.val) := by
    rcases le_or_gt a w with after|early
    · exact ⟨run.live _ ⟨after,hw.2⟩,run.tests _ ⟨after,hw.2⟩,
        q.cold_rim on (run.until after hw.2) (hw.2.trans short)⟩
    obtain ⟨old,back⟩ := q.early_date c (hw.1.trans le_self_add) early
    obtain ⟨row,low⟩ := q.settled_back (back.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old
    refine ⟨(row.2.2 k on).2,?_,?_⟩
    · refine early_test f q.core.size q.first q.hit on (back.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) (hw.2.trans (short.trans q.room.le))
        fun z t hit side _ _ _ => ?_
      exact free ⟨z,t,hit,side⟩
    rintro ⟨mark,high⟩
    change j.s.U-2*j.s.Q < (stateRow j.r j.h e.y w k).age.val at high
    have young := low k on
    rcases (row.2.2 k on).1.2 with still|⟨_,bare⟩
    · rw [on_still still] at young
      omega
    exact Bool.false_ne_true (bare.symm.trans mark)
  have col : MemberRun j.A y X u :=
    ⟨j.ground,Xu,fun w hw => (all w hw).1,fun w hw => (all w hw).2.1⟩
  obtain ⟨load,old,timer⟩ := q.tidy f c wide on (t:=X) le_self_add le_rfl
  exact unmarked_zero col span load old timer (fun w hw => (all w hw).2.2)

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
