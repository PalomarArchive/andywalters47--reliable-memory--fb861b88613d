module

public import Gacs.Paper.S17.RidgePaid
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

/-! §17.2. Produce a dated break in the opposite port with a genuine reserve on the fast timer. -/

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
namespace RecoveryWindow.Urgent
variable {e : j.RecoveryWindow} (q : e.Urgent i v a b) {r : Rims j.s}
include q


/-- The final armed state cannot be preceded by a fully paired read
within the funded terminal service. On a planted exterior this gives an actual
unpaired observation after an older positive contact. -/
theorem timed_source {c : Time} (rate : fundedLip j.s c) (f : funded j.s) (cover : e.contained r)
    {dir : Bool} (edge : mouth (j:=j) r k dir)
    (L : 46 ≤ r.L) (R : r.R+46 ≤ j.s.Q)
    (late : e.u+800000000020*j.s.high ≤ v) (bt : b ≤ t) (stop : t ≤ e.v)
    (short : t ≤ b+100000*j.s.high) (seen : e.planted r a t)
    (hot : j.flagged (Nineteen.place j.s e.y k) t = true)
    (due : j.dieLeft (Nineteen.place j.s e.y k) t = 1) :
    ∃ z ∈ Set.Ico a t,
      supportsAt (Control.cells (j.readControl (Nineteen.place j.s e.y k) z)) dir ∧
      0 < ((Control.read (j.readControl (Nineteen.place j.s e.y k) z)).side dir).healing.val ∧
      ∃ w, z ≤ w ∧ w+c*j.s.high < t ∧
        ¬paired (Control.cells (j.readControl (Nineteen.place j.s e.y k) w)) dir := by
  let x := Nineteen.place j.s e.y k
  have ext := edge.protected.1
  have tip : lip (j:=j) r k := by
    refine ⟨ext,?_⟩
    have eq := edge.2.2
    split at eq
    · exact .inl eq
    exact .inr eq
  obtain ⟨h,l,m,space,marked⟩ := q.paid_early rate f edge cover tip edge.protected.2.1 late bt stop short seen hot due
  have prev (y : Time) (yt : y ≤ t) : e.planted r a y :=
    fun k g w d => seen _ g _ ⟨d.1,d.2.trans yt⟩
  obtain ⟨z,u,_,meet,load⟩ := q.ridge_source f cover edge L R late l (m.trans stop)
    (m.trans short) (prev _ m) marked
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have run := q.standing cover ext ⟨ab.trans bt,stop⟩ seen
  let y := t-c*j.s.high
  have amt : c*j.s.high ≤ t := by
    exact (mul_le_mul_of_nonneg_right (le_add_self : c ≤ 2+c) zero_le).trans
      (le_add_self.trans space.le)
  have exact₀ : y+c*j.s.high = t := tsub_add_cancel_of_le amt
  have limit : z+2*j.s.high ≤ y := by
    apply le_of_add_le_add_right (a:=c*j.s.high)
    rw [exact₀,add_assoc,←add_mul]
    exact (add_le_add_left u.2.le _).trans space.le
  have right : y ≤ t := tsub_le_self
  have temp := run.during u.1 (le_self_add.trans limit) right
  obtain ⟨w,prior,end',_,write⟩ := temp.latest limit
  have when₀ : w ≤ t := end'.le.trans right
  have rear := (q.rear_lock f cover edge (by decide : 0 < delta)
    ⟨u.1.trans prior,when₀.trans stop⟩ (prev _ when₀)).2.2.1
  rw [show behind k dir 0 = k by simp [behind]] at rear
  refine ⟨z,⟨u.1,u.2.trans_le m⟩,meet,load,w,prior,
    (add_lt_add_left end' _).trans_eq exact₀,?_⟩
  intro link
  have calm : ¬anyExposed (Control.read (j.readControl x w)) := by
    rintro ⟨h,_,un,_⟩
    by_cases h₀ : h = dir
    · subst h; exact un link
    have same : h = !dir := by revert h₀; cases dir <;> cases h <;> decide
    subst h
    exact un rear
  have fresh : j.dieLeft x y = 264 := reset_paid (j.physical (atTime j.h w) x _ write)
    (run.live _ ⟨u.1.trans prior,when₀⟩) (run.live _ ⟨u.1.trans (le_self_add.trans limit),right⟩) calm
  have by₀ : b ≤ y := by
    apply le_of_add_le_add_right (a:=c*j.s.high)
    rw [exact₀]
    exact le_trans (add_le_add l (mul_le_mul_of_nonneg_right le_add_self zero_le)) space.le
  have cold : j.slowLeft x y = 2838 := slow_reset (j.physical (atTime j.h w) x _ write)
    (run.live _ ⟨u.1.trans prior,when₀⟩) (run.live _ ⟨u.1.trans (le_self_add.trans limit),right⟩) calm
  have armed := q.reservation rate f cover edge late stop short seen by₀ right fresh cold due
  exact armed.not_ge (exact₀.ge.trans
    (add_le_add_right (mul_le_mul_of_nonneg_right le_add_self zero_le) _))

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
