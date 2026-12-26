module

public import Gacs.Paper.S17.RidgeRate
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

/-! §17.2. Pin down the first settled Decay source before the terminal service. -/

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


/-- The old landing resets Die even if its final unexposed read
has just set Decaying at the higher port. -/
theorem fresh_death (g : k < j.s.Q) (clear : ¬e.scar k) :
    j.dieLeft (Nineteen.place j.s e.y k) b = 264 := by
  let y := Nineteen.place j.s e.y k
  have run := q.live g clear
  obtain ⟨w,d,l,_,call⟩ := run.latest q.land.near.le
  have date : w ∈ Set.Icc a b := ⟨d,l.le⟩
  refine reset_paid (j.physical (atTime j.h w) y _ call)
    (run.live _ date) (run.live _ ⟨run.first,le_rfl⟩) ?_
  rintro ⟨dir,_,unpaired,raw⟩
  have links := j.whole_readOn g (q.land.base _ date).1 (run.tests _ date)
  rcases links.2 dir with edge|seen
  · exact raw (.inl ⟨run.live _ date,edge⟩)
  exact unpaired seen.1


/-- The landing also resets the unprojected register of the long service. -/
theorem fresh_slow (g : k < j.s.Q) (clear : ¬e.scar k) :
    j.slowLeft (Nineteen.place j.s e.y k) b = 2838 := by
  let y := Nineteen.place j.s e.y k
  have run := q.live g clear
  obtain ⟨w,d,l,_,call⟩ := run.latest q.land.near.le
  have date : w ∈ Set.Icc a b := ⟨d,l.le⟩
  refine slow_reset (j.physical (atTime j.h w) y _ call)
    (run.live _ date) (run.live _ ⟨run.first,le_rfl⟩) ?_
  rintro ⟨dir,_,unpaired,raw⟩
  have links := j.whole_readOn g (q.land.base _ date).1 (run.tests _ date)
  rcases links.2 dir with edge|seen
  · exact raw (.inl ⟨run.live _ date,edge⟩)
  exact unpaired seen.1


/-- At the fast rate this is the unconditional last-margin bound.
The longer rate uses the deep-call test, including pending reads. -/
theorem reservation {dir : Bool} {c w : Time}
    (rate : fundedLip j.s c) (f : funded j.s) (cover : e.contained r)
    (edge : mouth (j:=j) r k dir) (late : e.u+800000000020*j.s.high ≤ v)
    (stop : t ≤ e.v) (short : t ≤ b+100000*j.s.high)
    (seen : e.planted r a t) (after : b ≤ w) (wt : w ≤ t)
    (hot : j.dieLeft (Nineteen.place j.s e.y k) w = 264)
    (cold : j.slowLeft (Nineteen.place j.s e.y k) w = 2838)
    (due : j.dieLeft (Nineteen.place j.s e.y k) t = 1) :
    w+(2+c)*j.s.high < t := by
  have ext := edge.protected.1
  have ab := (q.live ext.1 (cover _ ext.1 ext.2).2.1).first
  have run := q.standing cover ext ⟨ab.trans (after.trans wt),stop⟩ seen
  have part := run.during (ab.trans after) wt le_rfl
  rcases rate with rfl|⟨rfl,g⟩
  · rw [show (2:Time)+258=260 by norm_num]
    exact last_margin part hot.ge due
  rw [show (2:Time)+2825=2827 by norm_num]
  exact slow_margin part hot cold due ((q.paid_face f cover edge late stop short seen g).later after)

/-- The first mark that can lead to a loss on this lip was present
more than the funded delay plus two upper dwells before the armed terminal observation.
The proof allows it to have already been present at the landing. -/
theorem paid_early {dir : Bool} {c : Time} (rate : fundedLip j.s c)
    (f : funded j.s) (edge : mouth (j:=j) r k dir) (cover : e.contained r) (lip : RecoveryWindow.lip (j:=j) r k)
    (inset : recessed j.s 44 k) (late : e.u+800000000020*j.s.high ≤ v)
    (bt : b ≤ t) (stop : t ≤ e.v) (short : t ≤ b+100000*j.s.high)
    (seen : e.planted r a t)
    (hot : j.flagged (Nineteen.place j.s e.y k) t = true)
    (due : j.dieLeft (Nineteen.place j.s e.y k) t = 1) :
    ∃ w, b ≤ w ∧ w ≤ t ∧ w+(2+c)*j.s.high < t ∧
      j.flagged (Nineteen.place j.s e.y k) w = true := by
  let y := Nineteen.place j.s e.y k
  have clear := (cover _ lip.1.1 lip.1.2).2.1
  have ab := (q.live lip.1.1 clear).first
  have col := q.standing cover lip.1 ⟨ab.trans bt,stop⟩ seen
  have run := col.during ab bt le_rfl
  by_cases old : j.flagged y b = true
  · exact ⟨b,le_rfl,bt,q.reservation rate f cover edge late stop short seen
      le_rfl bt (q.fresh_death lip.1.1 clear) (q.fresh_slow lip.1.1 clear) due,old⟩
  have bill : 150004 ≤ j.markLeft y b := by
    change 150004 ≤ reloadCost (j.fields.delay (j.h (Nineteen.place j.s e.y k) b))
    rw [(e.pre_reset q.land q.prefixRow late inset ⟨ab,le_rfl⟩).2.2]
    decide
  obtain ⟨w,d,z,act,m,_,flag,why⟩ := j.immediate run short
    (Bool.eq_false_of_not_eq_true old) bill hot
  have minStart : a+j.s.high ≤ b := by
    have h := q.land.near
    rw [two_mul] at h
    exact (add_le_add_right le_self_add _).trans h.le
  have low : a < z := lt_of_add_lt_add_right ((minStart.trans d.1.le).trans_lt act.short)
  have end' := act.before.le.trans d.2
  have past : e.planted r a z := fun n g u h => seen _ g _ ⟨h.1,h.2.trans end'⟩
  have date : z ∈ Set.Icc a e.v := ⟨low.le,end'.trans stop⟩
  rcases why with ⟨_,_,bad|⟨mark,bad⟩⟩|⟨calm,_⟩
  · have none := q.ridge_zero cover lip.1 date past late inset
    change (j.fields.repair (j.h (Nineteen.place j.s e.y k) z)).healing.val = healSpan at bad
    rw [none] at bad
    exact False.elim (by revert bad;decide)
  · have age := q.ridge_dry cover lip.1 date (end'.trans short) past mark
    change j.s.U-2*j.s.Q < (stateRow j.r j.h e.y z k).age.val at bad
    omega
  have reset : j.dieLeft y w = 264 := reset_paid
    (j.physical (atTime j.h z) y _ act.called) m (run.live _ ⟨d.1.le,d.2⟩) calm
  exact ⟨w,d.1.le,d.2,q.reservation rate f cover edge late stop short seen
    d.1.le d.2 reset (slow_reset (j.physical (atTime j.h z) y _ act.called) m
      (run.live _ ⟨d.1.le,d.2⟩) calm) due,flag⟩

end RecoveryWindow.Urgent
end Stage

end
end Gacs.Paper.Frontier
