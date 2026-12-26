module

public import Recall22.Dates

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Glass.Recall
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Gacs.Paper.Uniform Live Live.Parity Live.Recover Pulse Height Start.LiftSlot
open Caller.Field Live.Access Template
open scoped Classical Control Template.Eval
noncomputable section
set_option maxRecDepth 4400
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 6000
open Splice Gap15 Seventeen.Locus Ribbon RS
open Stage Stage.Ballot Stage.Pending
open WorkBand.Cycle WorkBand.Cycle.Shelter WorkBand.Cycle.Shelter.Duet
open WorkBand.Cycle.Shelter.Duet.FirstInk

open Ridge Ridge.Barrier Damage
variable {g : Goal} {j : MachineStage g} {o x X : ℤ} {a b t v u w h r p q : Time}
    {i k n : ℕ} {y : ℤ} {z c l : Time} {dye : Bool}


variable {e : j.New} {d s : Time} {scar : Fin 2 → ℕ}
open Stage.Doom

open Shoulder (Pick)
open Spine.Passage.Chain


theorem reserve (clear : j.clearBand o d v) (ready : d+56000001*j.s.high ≤ t)
    (endAt : t ≤ v) : Nineteen.reserve j.s j.L j.h o t := by
  rintro q early late ⟨y,loc,bad⟩
  have before := lt_of_add_lt_add_right (ready.trans_lt early)
  refine clear y ?_ q (before.trans_le le_self_add)
    (late.trans (add_le_add_left endAt _)) bad
  rw [Ten.in_I] at loc
  simp only [Bool.false_eq_true,ite_false] at loc
  change 10*o-1*(j.s.next.B:ℤ) ≤ 10*y ∧ 10*y < 10*o+11*(j.s.next.B:ℤ) at loc
  unfold Stage.reach
  omega

namespace Schedule
variable (f : Schedule j e c X h r z w)
include f

/-- A restored cohort would yield an actual candidate in the gap.
Only the local reserve is needed here. -/
theorem missing (from₀ : w ≤ t) (within : t ≤ w+100000000000000*j.s.high)
    (row : Nineteen.cohort j.r j.h e.x t) : False := by
  have pos := Damage.positive j.s
  have warm := f.warm.trans from₀
  have cost := f.lower.trans from₀
  have ready : h+40*j.s.high+56000001*j.s.high ≤ t := by
    rify at pos warm ⊢;linarith only [pos,warm]
  obtain ⟨u,ut,near,stamp⟩ :=
    Nineteen.cohort.latest (M:=j.M) row j.ground.regular rfl rfl rfl j.ground.tests
      (reserve f.cluster.dry ready (within.trans f.budget))
  have prior : r+j.s.high ≤ t := by
    rify at pos cost ⊢;linarith only [pos,cost]
  exact f.gap.gap u (lt_of_add_lt_add_right (prior.trans_lt near))
    (ut.trans_lt ((within.trans le_self_add).trans_lt f.finish)) stamp

theorem departure (from₀ : w ≤ t) (within : t ≤ w+84000000000000*j.s.high) :
    ExitIn j e.x t := by
  by_contra none
  have pos := Damage.positive j.s
  have warm := f.warm.trans from₀
  have floor : 4*j.s.high ≤ t :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4:Time) ≤ 60000000) zero_le).trans
      (le_add_self.trans warm)
  have dry : h+40*j.s.high+10*j.s.high ≤ t := by
    rify at pos warm ⊢;linarith only [pos,warm]
  have ready : traceStart j.s (h+40*j.s.high) ≤ t := by
    unfold traceStart
    rify at pos warm ⊢;linarith only [pos,warm]
  have space : t+3014000000000*j.s.high ≤ e.v := by
    apply le_trans _ f.budget
    rify at pos within ⊢;linarith only [pos,within]
  have now := e.cap.1.2.2
  have band : PaidBand (g:=g) j e.x t e.v := by
    refine ⟨(checked_from f.cluster.dry).later dry,now,floor,?_,space,?_⟩
    · exact fun _ date => f.stock _ ⟨ready.trans date.1,date.2⟩
    exact fun _ date _ mem => paid_if_no_exit none date mem
  obtain ⟨a,first,last,row⟩ := band.cohort
  have cap : a ≤ w+100000000000000*j.s.high := by
    rify at last within pos ⊢;linarith only [last,within,pos]
  exact f.missing (from₀.trans (le_self_add.trans first)) cap (row a ⟨le_rfl,le_self_add⟩)

end Schedule
end
end Gacs.Paper.Frontier.Cradle.Glass.Recall
