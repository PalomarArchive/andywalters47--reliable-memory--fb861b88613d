module

public import Gacs.Paper.S17.Relight.SlotAge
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

/-! §17.2. Apply both input tests at the actual threatened lip, for MouthGoal. -/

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


namespace Urgent
variable (q : e.Urgent i v a b)
include q


variable {r : Rims j.s}

/-- An exterior site protected by the two monitored boundaries keeps its member and its age reserve.
The first 109 dwell bounds cover membership directly. After that
the facing member has already acquired full backing depth. -/
theorem monitored
    (f : funded j.s) (cover : e.contained r)
    (L : 45 ≤ r.L) (R : r.R+45 ≤ j.s.Q)
    (ext : flank (j:=j) r k) (later : b < t)
    (stop : t ≤ e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : ∀ n, flank (j:=j) r n → ∀ w ∈ Set.Ico a t, e.durable n w)
    (test : e.safeMouth r v a b t) : e.durable k t := by
  let y := Nineteen.place j.s e.y k
  have inside := (cover _ ext.1 ext.2).2.1
  have start := q.holdsOutside ext.1 inside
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
  obtain ⟨dir,edge⟩ : ∃ dir, mouth (j:=j) r k dir := by
    rcases tip.2 with yes|no
    · exact ⟨true,L,R,yes⟩
    exact ⟨false,L,R,no⟩
  obtain ⟨aim,charge⟩ := test k dir edge u w bw wt read past
  have live : member j.A y w := by
    rcases le_or_gt w (v+109*j.s.high) with early|late
    · exact start.live _ ⟨ab.trans bw.le,early⟩
    have ready : a+44*j.s.high ≤ u := by
      apply le_of_add_le_add_right (a:=j.s.high)
      rw [add_assoc,show 44*j.s.high+j.s.high=45*j.s.high by ring]
      have av := ab.trans q.land.drySide.le
      exact (add_le_add av (mul_le_mul_of_nonneg_right (by norm_num) zero_le)).trans
        (late.le.trans read.short.le)
    apply Classical.byContradiction
    intro gone
    obtain ⟨dead,one,hot,openFace⟩ := q.ridge_departure_at f cover edge
      (ut.le.trans stop)
      (q.dry_through_budget cover ext ⟨au,ut.le.trans stop⟩ (ut.le.trans short) past) past ready read gone
    exact charge late dead one hot openFace
  have price : (j.A.F (j.A.h y w)).age.on ≤ (stateRow j.r j.h e.y u k).age.on+1 :=
    forward_price (j:=j) (j.physical (atTime j.h u) y _ read.called) mem live aim
  have := q.core.size
  exact bad ⟨live, by omega⟩
end Urgent
end RecoveryWindow
end Stage

end
end Gacs.Paper.Frontier
