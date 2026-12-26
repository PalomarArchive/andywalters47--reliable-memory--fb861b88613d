module

public import Bind22.Pin
public import Bind22.Trim
public import Bind22.WideOpen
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

/-! The real member grant closes both the seed and the single remaining seam. -/

@[expose] public section

namespace Gacs.Paper.Frontier.GTargets
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen Gap15
open Stage Stage.RecoveryWindow Stage.Chain
open scoped Classical ENNReal

noncomputable section
set_option autoImplicit false

theorem seam_paid : NoSeam := by
  intro g j init e i v a b q r shape k s
  have f := Stage.paid (Assembly.receiver.room g) j
  have big := le_trans (by decide : 400000000 ≤ 2*SelfOrg.cost) (Assembly.receiver.large g)
  apply q.trim_bind (k:=k) (s:=s) f init big (seat_writes j) (bound_wish j) shape.clear shape.long shape.size
  rcases shape.ends with ⟨left,room,out⟩ | ⟨right,room,out⟩
  · exact .inl ⟨left,room,fun n hn hit => out n hn (sore_of_scar hit)⟩
  · exact .inr ⟨right,room,fun n hn on hit => out n hn on (sore_of_scar hit)⟩

set_option maxHeartbeats 2000000 in
theorem end_binds_paid : EndBinds := by
  intro g j _ e _ i v a b p rem r shape held
  have q := rem.toUrgent
  have f := Stage.paid (Assembly.receiver.room g) j
  have large := q.core.size
  have long := shape.long
  have small := shape.size
  have cap := dusk_room55 j v
  constructor
  · intro R u B T born after before own z read k lk kr
    obtain ⟨_,room,out⟩ := shape.ends.resolve_left (by rintro ⟨_,h,_⟩; omega)
    let m := r.L+21
    have on : m < j.s.Q := by dsimp [m]; omega
    have free : ¬e.scar m := fun hit => out m le_rfl on (sore_of_scar hit)
    have way : center j.s+22 ≤ (m:ℤ) := by unfold center; dsimp [m]; omega
    obtain ⟨u',t',take,parent⟩ := q.seed_date (dir:=false) f on free way
      (before.trans cap) born after own read
    let K (x : ℕ) := m-x
    have hold := held (r.L-1) ⟨by omega,.inl (by omega)⟩
    have ties := q.end_bind (n:=21) (dir:=false) f (seat_writes j) (bound_wish j) K (by decide) (by decide)
      (by intro x hx; dsimp [K]; omega)
      (by intro x hx; simp only [K,sign,Bool.false_eq_true,ite_false]; omega)
      (by change j.s.Q ≤ m-0+22; dsimp [m]; omega) (read.2.trans (before.trans cap)) take parent
      (by
        rw [show K (21+1) = r.L-1 by dsimp [K,m]; omega]
        exact fun t ht => hold t ⟨ht.1,ht.2.trans (read.2.trans before)⟩)
    have tie := ties (m-1-k) (by dsimp [m]; omega)
    change e.tied (m-(m-1-k+1)) _ at tie
    rwa [show m-(m-1-k+1)=k by dsimp [m]; omega] at tie
  · intro L u B T born after before own z read k lk kr
    obtain ⟨_,room,out⟩ := shape.ends.resolve_right (by rintro ⟨_,h,_⟩; omega)
    let m := r.R-22
    have on : m < j.s.Q := by dsimp [m]; omega
    have free : ¬e.scar m := fun hit => out m (by dsimp [m]; omega) (sore_of_scar hit)
    have way : (m:ℤ)+22 ≤ center j.s := by unfold center; dsimp [m]; omega
    obtain ⟨u',t',take,parent⟩ := q.seed_date (dir:=true) f on free way
      (before.trans cap) born after own read
    let K (x : ℕ) := m+x
    have hold := held r.R ⟨by omega,.inr le_rfl⟩
    have ties := q.end_bind (n:=21) (dir:=true) f (seat_writes j) (bound_wish j) K (by decide) (by decide)
      (by intro x hx; dsimp [K,m]; omega)
      (by intro x hx; simp only [K,sign,ite_true]; omega)
      (by change m+0 ≤ 21; dsimp [m]; omega) (read.2.trans (before.trans cap)) take parent
      (by
        rw [show K (21+1) = r.R by dsimp [K,m]; omega]
        exact fun t ht => hold t ⟨ht.1,ht.2.trans (read.2.trans before)⟩)
    have tie := ties (k-m) (by dsimp [m]; omega)
    change e.tied (m+(k-m)) _ at tie
    rwa [show m+(k-m)=k by dsimp [m]; omega] at tie

theorem wide_paid : WideLate := by
  intro g j init e req i v a b r rem _ _ _ _ near off
  exact wide_late end_binds_paid (seam_shut_of_no_seam seam_paid) g j init e req rem near off

theorem relight_on : actualOn ‹_› := bind_consumer wide_paid

omit [Gacs.Paper.Frontier.Shift] in
theorem relight_bound : actual := @relight_on Gacs.Paper.Frontier.Shift.stored
end
end Gacs.Paper.Frontier.GTargets
