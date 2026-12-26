module

public import Gacs.Paper.S17.ScarReturn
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

/-! §17.2(2). Push a hypothetical last-age nonmember ninety-six pitches into a column clear throughout the incident. -/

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
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b)
    {u : Time} (f : funded j.s) (dates : OrderedSurvey j.s u b v) (on : k < j.s.Q)
include q f dates on

set_option maxRecDepth 4096 in
/-- Express the exterior witness at an actual date. No current
endpoint member or former control state is assumed. -/
theorem displaced (bad : ¬Quiet j.s j.L j.h (Nineteen.place j.s e.y k) u
      (v+60000000*j.s.high))
    (date : t ∈ Set.Icc (v+51190*j.s.high) (v+60000000*j.s.high))
    (stock : Mature (atCell j.A ⟨Nineteen.place j.s e.y k,t⟩) 6463) :
    ∃ y o r w, Approach j.A o (Nineteen.place j.s e.y k) y t r 96 ∧
      v+22*j.s.high ≤ w ∧ w ≤ t ∧ Quiet j.s j.L j.h y u (v+60000000*j.s.high) ∧
      Mature (atCell j.A ⟨y,w⟩) (15000000*j.s.Q) ∧
      Twelve.colony y (atCell j.A ⟨y,w⟩).toHead = o := by
  have large := q.core.size
  let x := Nineteen.place j.s e.y k
  obtain ⟨r,h⟩ := choose_side j.A x t (show 200 ≤ j.s.Q by omega)
  let y := (Locus.ray j.s x r).place 96
  have away : |y-x|=96*(j.s.B:ℤ) := by simpa using ray_distance j.s x r 96
  have margin : 25*|y-x| ≤ (j.s.next.B:ℤ) := by
    rw [away,←mul_assoc,(limits j.s).1,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have quiet := q.far_band f dates on bad (x:=y) (by
    rw [show Nineteen.place j.s e.y k=x from rfl,away]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (margin.trans (by omega))
  have after (z : ℤ) (m : 25*|z-y| ≤ (j.s.next.B:ℤ)) :
      Quiet j.s j.L j.h z (v+20*j.s.high) (v+60000000*j.s.high) := by
    apply q.after_band f dates on
    change 25*|z-x| ≤ _
    rw [abs_eq_max_neg] at margin m ⊢
    omega
  have warm : 2*j.s.high ≤ v+20*j.s.high :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:Time) ≤ 20) zero_le) le_add_self
  have span : v+60000000*j.s.high ≤ v+20*j.s.high+reachSpan j.s := by
    have paid : u ≤ v := (le_self_add.trans (le_self_add.trans dates.stop)).trans q.land.drySide.le
    exact dates.bound.trans (add_le_add_left (paid.trans le_self_add) _)
  have early : v+20*j.s.high+j.s.high < v+22*j.s.high := by
    rw [add_assoc,←add_one_mul]
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num)
      (j.M.P.pos.trans_le j.M.P.ordered)) _
  have wait : v+22*j.s.high+oldLag j.s 96 ≤ t := by
    rw [show v+22*j.s.high+oldLag j.s 96=v+51190*j.s.high by unfold oldLag;push_cast;ring]
    exact date.1
  have limit : 6463+1203*96 ≤ lossJ j.s := by
    unfold lossJ budgetJ
    rw [show attribUnits = 846302829 by decide]
    omega
  obtain ⟨w,⟨d₀,d₁⟩,prev,base⟩ := h.stock_endpoint (j.protocol f).table j.orders
    (realClock j) (actualPurge j)
    (fun z m => j.quiet_column (after z m) warm)
    (fun z m v' g => j.quiet_see (after z m) warm g.1 g.2) span
    (show 25*96 ≤ j.s.Q by omega) stock limit early wait date.2
  refine ⟨y,_,r,w,h,d₀,d₁,quiet,⟨prev.live,prev.former,?_⟩,base⟩
  exact prev.age.trans (Nat.add_le_add_left (by omega) _)
end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
