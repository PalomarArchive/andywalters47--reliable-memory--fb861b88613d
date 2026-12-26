module

public import Gacs.Paper.S17.ScarDates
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

/-! §17.2(2). Recover the actual comparison collars before and after the island. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {u : Time}
    (f : funded j.s) (dates : OrderedSurvey j.s u b v) (on : k < j.s.Q)
include q f dates on

/-- All needed reads before and after the damage use at most
the direct test. The earlier time range ends strictly before the
first possible damage, with the forward guard margin included. -/
theorem before_band (band : 25*|x-Nineteen.place j.s e.y k| ≤ (j.s.next.B:ℤ)) :
    Quiet j.s j.L j.h x u (inspectEnd j.s u) := by
  intro y test t recent last bad
  have end₀ := le_self_add.trans dates.stop
  have late : t ≤ v+60000000*j.s.high+3*j.s.high :=
    last.trans (add_le_add_left ((end₀.trans q.land.drySide.le).trans le_self_add) _)
  have g := q.supplied f dates on (band.trans (by omega)) test recent late bad
  have short := (e.close_by q.hit ⟨y,g⟩).1
  apply short.not_ge
  apply (add_le_add_left last (15*j.s.high)).trans
  rw [add_assoc,←add_mul,show (3:Time)+15=18 by norm_num]
  exact dates.stop.trans q.land.drySide.le

theorem after_band (band : 25*|x-Nineteen.place j.s e.y k| ≤ 2*(j.s.next.B:ℤ)) :
    Quiet j.s j.L j.h x (v+20*j.s.high) (v+60000000*j.s.high) := by
  intro y test t recent last bad
  have early : u ≤ v := (le_self_add.trans (le_self_add.trans dates.stop)).trans q.land.drySide.le
  have g := q.supplied f dates on band test ((early.trans le_self_add).trans_lt recent) last bad
  have short := (e.close_by q.hit ⟨y,g⟩).2
  apply short.not_ge
  rw [show v+20*j.s.high=v+15*j.s.high+5*j.s.high by ring] at recent
  exact (lt_of_add_lt_add_right recent).le

/-- If the address itself was not quiet, every displaced
inspection at least 25 slots away saw the whole quiet interval.
This guard includes displaced bases outside the colony. -/
theorem far_band (missing : ¬Quiet j.s j.L j.h (Nineteen.place j.s e.y k)
      u (v+60000000*j.s.high))
    (far : 25*(j.s.B:ℤ) ≤ |x-Nineteen.place j.s e.y k|)
    (band : 25*|x-Nineteen.place j.s e.y k| ≤ 2*(j.s.next.B:ℤ)) :
    Quiet j.s j.L j.h x u (v+60000000*j.s.high) := by
  intro y near t recent last bad
  have g := q.supplied f dates on band near recent last bad
  unfold Quiet at missing
  push Not at missing
  obtain ⟨z,close,w,pre₀,end₀,worst⟩ := missing
  have c := q.supplied f dates on (x:=Nineteen.place j.s e.y k) (by simp)
    close pre₀ end₀ worst
  have short := cluster g c
  rw [abs_le] at close near
  rw [abs_lt] at short
  rw [abs_eq_max_neg] at far
  omega

/-- Each exposed address with a genuine possible injury has a
clear inward approach starting at the 192nd pitch. -/
theorem inspection {r : Bool} (out : Outer j.s e.y (Nineteen.place j.s e.y k) r)
    (bad : ¬Quiet j.s j.L j.h (Nineteen.place j.s e.y k) u (v+60000000*j.s.high)) :
    InspectionBand j.r j.h e.y k r u (inspectEnd j.s u) b := by
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have last : b ≤ v+60000000*j.s.high := q.land.drySide.le.trans le_self_add
  refine ⟨dates.begun,dates.room,le_self_add.trans dates.stop,last.trans dates.bound,on,
    (q.land.base b ⟨ab,le_rfl⟩).1.cohort,out,fun _ g => q.before_band f dates on g,
    6,le_rfl,?_⟩
  intro n m
  refine Quiet.inside (q.far_band f dates on bad ?_ ?_) le_rfl last
  · rw [ray_distance]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  rw [ray_distance,(limits j.s).1,Nat.cast_mul,← mul_assoc,← mul_assoc]
  have h := q.core.size
  exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
