module

public import Gacs.Paper.S17.ScarLedger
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

/-! §17.2(2). Pay for an earlier inspection band and a comparison beyond the damaged interval. -/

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

open Seventeen.Locus
namespace RecoveryWindow
/-- Leave the whole last third before the observed row available
for damage, and keep the earlier 200 billion dwells clean. -/
def inspectEnd (s : Level) (u : Time) := u+200000000000*s.high

/-- Precise calendar for the two searches. No further validity
condition outside the centered test is used. -/
structure OrderedSurvey (s : Level) (u b v : Time) : Prop where
  begun : 2*s.high ≤ u
  room : u+100000000000*s.high ≤ inspectEnd s u
  stop : inspectEnd s u+18*s.high ≤ b
  bound : v+60000000*s.high ≤ u+reachSpan s

namespace Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
include q

/-- The only earlier-history estimate needed by the post-impact
search follows from an actual stamp and the startup rule. -/
theorem paid_dates (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) :
    ∃ u, OrderedSurvey j.s u b v := by
  have early := q.late_start f init big
  obtain ⟨u,t⟩ := exists_add_of_le (le_trans
    (mul_le_mul_of_nonneg_right (by norm_num : (300000000000:Time) ≤ 300000000002) zero_le)
    early.le)
  rw [add_comm] at t
  refine ⟨u,?_,add_le_add_right (mul_le_mul_of_nonneg_right
    (by norm_num : (100000000000:Time) ≤ 200000000000) zero_le) _,?_,?_⟩
  · suffices 2*j.s.high+300000000000*j.s.high ≤ u+300000000000*j.s.high from
      le_of_add_le_add_right this
    rw [←add_mul,show (2:Time)+300000000000=300000000002 by norm_num,← t]
    exact early.le
  · unfold inspectEnd
    rw [t,add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  · have q₀ := q.core.size
    apply (add_le_add_left q.land.room _).trans
    rw [t,add_assoc,add_assoc,←add_mul,←add_mul]
    unfold reachSpan
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_right _ zero_le
    norm_num
    exact_mod_cast (by omega : 300060000020 ≤ 10000000*j.s.Q)

variable {u : Time}

/-- Four-percent inspections displaced by an additional four
percent still have all five lower pitches of read support. -/
theorem supplied (f : funded j.s) (dates : OrderedSurvey j.s u b v)
    (on : k < j.s.Q) (band : 25*|x-Nineteen.place j.s e.y k| ≤ 2*(j.s.next.B:ℤ))
    {y : ℤ} (near : |y-x| ≤ 6*(j.s.B:ℤ))
    (time : u < t+5*j.s.high) (last : t ≤ v+60000000*j.s.high+3*j.s.high)
    (bad : j.h y t ∈ j.L.L.bad) :
    hitAt j.s j.L j.h e.y e.a false y t := by
  have span : b ≤ u+reachSpan j.s := q.land.drySide.le.trans
    (le_self_add.trans dates.bound)
  have width : 1000*(j.s.B:ℤ) ≤ (j.s.next.B:ℤ) := by
    rw [(limits j.s).1,Nat.cast_mul]
    have := q.core.size
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  apply q.record_hit f on _ (inspection_time span time) last bad
  rw [abs_le] at near
  rw [abs_eq_max_neg] at band ⊢
  omega
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
