module

public import Mine.ShoreBay
public import Mine.ShoreFace
public import Gacs.Paper.S17.Relight.BandOutside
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

/-! §17.2. At a genuine 22-pitch inlet membership, by itself, pays the missing age
condition. Adapted from BandWatch.monitored and through_slots, using Claude's
ShoreFace at the two actual edge reads. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Stage Stage.RecoveryWindow Stage.Chain Gap15
open scoped Classical ENNReal
noncomputable section
namespace GTargets
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow}
  {i k : ℕ} {a b t v : Time} {r : Rims j.s}

/-- At the first terminal visit the only possible backwards move would be on a lip.
The same patient stamp as for the membership test rules out a downwards correction. -/
theorem bay_retain_age (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : Inlet e r) (ext : flank (j:=j) r k) (later : b < t)
    (stop : t ≤ e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : ∀ n, flank (j:=j) r n → ∀ w ∈ Set.Ico a t, e.durable n w)
    (hold : ∀ w ∈ Set.Icc a t, member j.A (Nineteen.place j.s e.y k) w) : e.durable k t := by
  have cover := shape.bay.cover
  let y := Nineteen.place j.s e.y k
  have inside := (cover _ ext.1 ext.2).2.1
  have lag : a+j.s.high ≤ b := by
    have paid := q.land.near
    rw [two_mul] at paid
    exact (add_le_add_right le_self_add _).trans paid.le
  have ab : a ≤ b := le_self_add.trans lag
  by_contra lost
  obtain ⟨w,bw,wt,sw,bad,_⟩ := firstExit (x:=y)
    (P:=fun z => (j.A.F z).kind = .member ∧ (j.A.F z).age.on < j.s.U-1)
    j.ground.regular.right j.ground.regular.finite later.le
    (q.start_row ext.1 ⟨ab,le_rfl⟩) lost
  have safe := q.tested ext.1 inside (ab.trans bw.le) (wt.trans stop)
  obtain ⟨u,read,mem⟩ := outgoing (x:=y) bw safe sw
    (fun _ h => (seen k ext _ ⟨ab.trans h.1,h.2.trans_le wt⟩).1)
  have au := (lt_of_add_lt_add_right ((lag.trans bw.le).trans_lt read.short)).le
  have ut := read.before.trans_le wt
  have past : e.planted r a u := fun n side z d => seen n side z ⟨d.1,d.2.trans_lt ut⟩
  have age := q.age_through_budget cover ext ⟨au,ut.le.trans stop⟩ (ut.le.trans short) past
  by_cases tip : lip (j:=j) r k
  case neg =>
    have ports := q.ridge_ports f cover ext tip ⟨au,ut.le.trans stop⟩ past
    have step := j.whole_writeOn (j.physical (atTime j.h u) y _ read.called) mem ports
      (seen k ext u ⟨au,ut⟩).2
    have price : (j.A.F (j.A.h y w)).age.on ≤ (stateRow j.r j.h e.y u k).age.on+1 := step.2
    have := q.core.size
    exact bad ⟨step.1,by omega⟩
  have L := shape.bay.l
  have R := shape.bay.h
  have live := hold w ⟨ab.trans bw.le,wt⟩
  obtain ⟨dir,edge⟩ : ∃ dir : Bool, if dir then k+1 = r.L else k = r.R := by
    rcases tip.2 with yes|no
    · exact ⟨true,yes⟩
    exact ⟨false,no⟩
  have aim := q.shore_age f cover shape.gap (by omega) (by omega) (Stage.settled_width j big)
    (q.late_start f init big) edge au (ut.le.trans short) past
  have price : (j.A.F (j.A.h y w)).age.on ≤ (stateRow j.r j.h e.y u k).age.on+1 :=
    forward_price (j:=j) (j.physical (atTime j.h u) y _ read.called) mem live aim
  have := q.core.size
  exact bad ⟨live, by omega⟩

/-- Exterior membership implies the planted conclusion of BayCrowd. -/
theorem bay_age_of_hold (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (shape : Inlet e r)
    (hold : ∀ k, flank (j:=j) r k → ∀ t ∈ Set.Icc a (lastDate j v), member j.A (Nineteen.place j.s e.y k) t) :
    e.planted r a (lastDate j v) := by
  intro k side c date
  have time : lastDate j v ≤ v+60000000*j.s.high := (last_date j v).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have stop := time.trans q.room.le
  let P := fun c : Config ℤ j.L.S => ∀ l, flank (j:=j) r l →
    let z := j.A.F (c (Nineteen.place j.s e.y l))
    z.kind = .member ∧ z.age.on < j.s.U-1
  suffices h : P (atTime j.h c) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=c) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro w h old l pos
  rcases le_or_gt w b with early|later
  · exact q.start_row pos.1 ⟨h.1,early⟩
  have present := h.2.trans date.2
  have last := present.trans stop
  have short := present.trans time
  have seen (n : ℕ) (z : flank (j:=j) r n) (u : Time) (p : u ∈ Set.Ico a w) :
      e.durable n u := old u p n z
  exact bay_retain_age q f init big shape pos later last short seen
    (fun u d => hold _ pos _ ⟨d.1,d.2.trans present⟩)
#print axioms bay_age_of_hold
end GTargets
end
end Gacs.Paper.Frontier
