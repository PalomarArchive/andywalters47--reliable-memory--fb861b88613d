module

public import Zero22.Depth
public import Zero22.Safe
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

/-! Member-only induction at the actual exterior and its use at clearance. -/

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
    {r : Rims j.s} {i k : ℕ} {v a b t w X T : Time}

namespace Urgent
variable (q : e.Urgent i v a b)
include q

/-- At the read of an exterior departure, the timer excludes the mark
and the tested rear excludes a thin uncovered port. The two other
causes would require a retirement order strictly above decision. -/
theorem flank_write (f : funded j.s) (c : Calendar e v b X)
    (wide : 900000000000 ≤ j.s.Q) (cover : e.nearClear r) (room : rearRoom (j:=j) r)
    (g : flank (j:=j) r k) (seen : e.heldFlanks r a t)
    (late : v+44*j.s.high ≤ t) (bound : t ≤ v+1529000*j.s.high)
    (read : PhysicalRead j.A (Nineteen.place j.s e.y k) t w) :
    member j.A (Nineteen.place j.s e.y k) w := by
  let y := Nineteen.place j.s e.y k
  have av : a ≤ v := le_self_add.trans (q.land.near.le.trans q.land.drySide.le)
  have ready : a+2*j.s.high+42*j.s.high ≤ t := by
    refine le_trans ?_ ((add_le_add_left av _).trans late)
    rw [add_assoc,←add_mul]
    exact le_of_eq (by norm_num)
  have short : t ≤ v+60000000*j.s.high := bound.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have date : t ∈ Set.Icc a e.v := ⟨(le_self_add.trans le_self_add).trans ready,short.trans q.room.le⟩
  have run := q.flank_run cover g date seen
  have cold := q.cold_rim g.1 run short
  have mem := run.live t ⟨date.1,le_rfl⟩
  by_contra gone
  rcases departure (j.physical (atTime j.h t) y _ read.called) mem gone with
    ⟨done,marked⟩|⟨_,_,why⟩
  · apply cold
    refine ⟨marked,?_⟩
    have cut : (stateRow j.r j.h e.y t k).age.val = j.s.U-1 := done.1
    rw [cut]
    have := g.1
    unfold Level.U Level.stop
    omega
  rcases why with ⟨side,blocked,exposed,thin|old|hot⟩|⟨decay,_⟩
  · have edge := q.faces_opening f cover room g date seen blocked (Control.purge_member _
      (show (j.readControl (Nineteen.place j.s e.y k) t).center.2.kind = .member from mem) exposed)
    have deep := (q.flank_back f cover edge date.2 seen).deep j.writesFace ready le_rfl
    exact deep.not_ge thin
  · exact old mem
  · exact cold hot
  have off := q.clear_flank f c wide g.1 (cover _ g.1 g.2) run
    (c.before.le.trans (le_self_add.trans late)) bound
  exact Bool.noConfusion (off.symm.trans decay)

/-- There is no first loss of any exterior member while the interval
of timer protection is paid. This allows one flank to be empty. -/
theorem held_exterior (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
    (cover : e.nearClear r) (room : rearRoom (j:=j) r) (bound : T ≤ v+1529000*j.s.high) :
    e.heldFlanks r a T := by
  have wide := Stage.settled_width j big
  obtain ⟨X,c⟩ := q.calendar (q.late_start f init big)
  have stop : T ≤ e.v := bound.trans ((add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans q.room.le)
  let P := fun row : Config ℤ j.L.S => ∀ n, flank (j:=j) r n →
    (j.A.F (row (Nineteen.place j.s e.y n))).kind = .member
  intro k side z date
  suffices h : P (atTime j.h z) from h k side
  refine row_induction (g:=j.h) (a:=a) (b:=z) (grid p.qread j.w j.n)
    P ?_ ⟨date.1,le_rfl⟩
  intro t ht old n pos
  let y := Nineteen.place j.s e.y n
  have free := cover n pos.1 pos.2
  have start := q.holdsOutside pos.1 free
  rcases le_or_gt t (v+109*j.s.high) with early|later
  · exact start.live _ ⟨ht.1,early⟩
  by_contra lost
  obtain ⟨w,late,wt,sw,bad,alive⟩ := firstExit (x:=y)
    (P:=fun row => (j.A.F row).kind = .member)
    j.ground.regular.right j.ground.regular.finite later.le
    (start.live _ ⟨start.first,le_rfl⟩) lost
  have tT := ht.2.trans date.2
  have safe := q.tested pos.1 free (start.first.trans late.le) (wt.trans (tT.trans stop))
  obtain ⟨u,read,_⟩ := outgoing (x:=y) late safe sw
    (fun _ h => alive _ h.1 h.2)
  have ready : v+44*j.s.high ≤ u := by
    apply le_of_add_le_add_right (a:=j.s.high)
    rw [add_assoc,show 44*j.s.high+j.s.high=45*j.s.high by ring]
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
      (late.le.trans read.short.le)
  have ut := read.before.trans_le wt
  have seen : e.heldFlanks r a u := fun m fl l hl => old l ⟨hl.1,hl.2.trans_lt ut⟩ m fl
  exact bad (q.flank_write f c wide cover room pos seen ready
    (ut.le.trans (tT.trans bound)) read)

end Urgent
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open Stage Stage.RecoveryWindow Stage.RecoveryWindow.Spread
open scoped Classical ENNReal
noncomputable section

/-- Clearance retains a normally addressed exterior of the selected rims. -/
theorem clearing_exterior [Gacs.Paper.Frontier.Shift] : ClearingExterior := by
  intro g j init e _ i v a b r rem _ _
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  have q := rem.toUrgent
  obtain ⟨window,cover,room⟩ := clear_rims q.core.size rem.hitSite
  have dawn : start j v = v+51190*j.s.high := by
    change v+45490*j.s.high+5700*j.s.high = _
    ring
  have early : v ≤ start j v := by rw [dawn]; exact le_self_add
  have bound : start j v ≤ v+1529000*j.s.high := by
    rw [dawn]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have seen := q.held_exterior f init big cover room bound
  have date : start j v ∈ Set.Icc a e.v := by
    refine ⟨le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans early)),?_⟩
    exact bound.trans ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans
      q.room.le)
  refine ⟨window,?_⟩
  intro k on out
  have run := q.flank_run cover ⟨on,out⟩ date seen
  exact ⟨run.live _ ⟨date.1,le_rfl⟩,q.still_at f on run⟩

end
end Gacs.Paper.Frontier.GTargets
