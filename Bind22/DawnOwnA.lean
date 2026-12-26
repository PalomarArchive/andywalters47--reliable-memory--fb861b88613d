module

public import Gacs.Paper.S17.Relight.GuardEnds
public import Bind22.AgeCloseA
public import Bind22.BandTiesB
public import Bind22.LoadOwnA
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

/-! Rows of own members from 23 dwells after the strike on, with no use of dawn. An own member stays own along its
life, and its linked neighbours are own. A lost own member that is not under an order to retire is open on a side where
the row goes on. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w x z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- An own member stays own along its life. -/
theorem own_run_w (f : funded j.s) (run : MemberRun j.A (Seventeen.baseAt j.A e.y k) a t) :
    e.Own_w k a ↔ e.Own_w k t := by
  have keep := j.stored f run run.first le_rfl
  have same : e.Idx_w k a ↔ e.Idx_w k t := by
    unfold Idx_w index
    change (((j.markAt (Seventeen.baseAt j.A e.y k) a).addr:ℤ)) % _ = _ ↔
      (((j.markAt (Seventeen.baseAt j.A e.y k) t).addr:ℤ)) % _ = _
    rw [keep]
  rw [own_iff_w,own_iff_w,same]
  exact ⟨fun h => ⟨run.live t ⟨run.first,le_rfl⟩,h.2⟩,fun h => ⟨run.live a ⟨le_rfl,run.first⟩,h.2⟩⟩

/-- The right neighbour linked to an own member is own. -/
theorem own_up (on : k+1 < j.s.Q) (h : e.tied k z) (own : e.Own_w k z) : e.Own_w (k+1) z := by
  obtain ⟨-,ix⟩ := own_iff_w.mp own
  have off : onward j.s k true := on
  have sib : siblings (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩)
      (atCell j.A ⟨near j.A (Seventeen.baseAt j.A e.y k) true,z⟩) true := joint_contact.mp h.2.2
  rw [beside_walk_w off] at sib
  have ne : ¬endCell true (atCell j.A ⟨Seventeen.baseAt j.A e.y k,z⟩).toHead := by
    intro en
    unfold Idx_w at ix
    unfold endCell endAddr at en
    rw [ix] at en
    simp only [ite_true] at en
    have en' : (k:ℤ) = (j.s.Q:ℤ)-1 := en
    omega
  have := (idx_side_w ix off sib ne).1
  simp only [Support.walk,ite_true] at this
  exact own_iff_w.mpr ⟨h.2.1,this⟩

/-- The left neighbour linked to an own member is own. -/
theorem own_down (h : e.tied k z) (own : e.Own_w (k+1) z) : e.Own_w k z := by
  obtain ⟨-,ix⟩ := own_iff_w.mp own
  have off : onward j.s (k+1) false := by simp [onward]
  have sib : siblings (atCell j.A ⟨Seventeen.baseAt j.A e.y (k+1),z⟩)
      (atCell j.A ⟨near j.A (Seventeen.baseAt j.A e.y (k+1)) false,z⟩) false := joint_back.mp h.2.2
  rw [beside_walk_w off] at sib
  have ne : ¬endCell false (atCell j.A ⟨Seventeen.baseAt j.A e.y (k+1),z⟩).toHead := by
    intro en
    unfold Idx_w at ix
    unfold endCell endAddr at en
    rw [ix] at en
    simp only [Bool.false_eq_true,ite_false] at en
    omega
  have := (idx_side_w ix off sib ne).1
  simp only [Support.walk,Bool.false_eq_true,ite_false,Nat.add_sub_cancel] at this
  exact own_iff_w.mpr ⟨h.1,this⟩

section
variable (q : e.Urgent i v c b) (f : funded j.s)
include q

/-- The tests of a row pitch from 23 dwells after the strike on. -/
theorem Urgent.row_guard (on : k < j.s.Q) (lo : v+23*j.s.high ≤ t) (hi : t ≤ v+60000000*j.s.high) :
    guard j.M j.h (Seventeen.baseAt j.A e.y k) t true :=
  (first_tests q.hit q.room on hi).check (.inl rfl) lo le_rfl

/-- A stretch of membership of a row pitch is a member run. -/
theorem Urgent.row_life (on : k < j.s.Q) (lo : v+23*j.s.high ≤ a) (at' : a ≤ t) (hi : t ≤ v+60000000*j.s.high)
    (live : ∀ y ∈ Set.Icc a t, member j.A (Seventeen.baseAt j.A e.y k) y) :
    MemberRun j.A (Seventeen.baseAt j.A e.y k) a t :=
  ⟨j.ground,at',live,fun _ h => q.row_guard on (lo.trans h.1) (h.2.trans hi)⟩

include f

omit f in
/-- At its last read a lost own member that is not under an order to retire has a spent die timer and is open on a
side where the row goes on. -/
theorem Urgent.open_side (on : k < j.s.Q) (lo : v+23*j.s.high ≤ t) (hi : t ≤ v+60000000*j.s.high)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w) (own : e.Own_w k t)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) w) (calm : ¬e.centreOrder k t) :
    j.dieLeft (Seventeen.baseAt j.A e.y k) t = 1 ∧ ∃ side, onward j.s k side ∧ ¬e.bound_w k side t := by
  obtain ⟨live,ix⟩ := own_iff_w.mp own
  have guard' := q.row_guard on lo hi
  have m : (j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.kind = .member := live
  rcases departure (j.physical (atTime j.h t) _ _ act.called) m gone with fin|⟨die,one,why⟩
  · have last : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val = j.s.U-1 := fin.1.1
    have same : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val =
        (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).age.val :=
      congrArg (fun c => c.age.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))
    have doom : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true :=
      (congrArg (fun c => c.doomed) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))).trans fin.2
    have site : (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).addr.val = center j.s ∨
        Control.expelled (j.readControl (Seventeen.baseAt j.A e.y k) t) :=
      (fin.1.2.2.2.2.2.2 m fin.2).imp_left (congrArg (fun c => c.addr.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))).trans
    exact (calm ⟨doom,same.trans last,site⟩).elim
  refine ⟨final_bill die one,?_⟩
  have way (side : Bool) (free' : ¬endCell side (j.markAt (Seventeen.baseAt j.A e.y k) t).toHead) :
      onward j.s k side := idx_onward_w on ix free'
  rcases why with ⟨side,blocked,bare,-⟩|⟨-,side,-,apart,bare⟩
  · have off := way side (fun x => Control.purge_member _ m bare (.inl ⟨m,x⟩))
    refine ⟨side,off,fun tie => ?_⟩
    obtain ⟨peer,meet⟩ := tie off
    exact blocked (backed_side guard' meet (by rw [beside_walk_w off]; exact peer))
  have off := way side (fun x => bare (.inl ⟨m,x⟩))
  refine ⟨side,off,fun tie => ?_⟩
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground guard' (tie off).2).1
  exact apart ⟨pair.1,pair.2⟩

omit f in
/-- The same with links: one of the two links of the lost member is missing at its last read. -/
theorem Urgent.open_tie (on : k < j.s.Q) (lo : v+23*j.s.high ≤ t) (hi : t ≤ v+60000000*j.s.high)
    (act : PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w) (own : e.Own_w k t)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) w) (calm : ¬e.centreOrder k t) :
    j.dieLeft (Seventeen.baseAt j.A e.y k) t = 1 ∧ ((0 < k ∧ ¬e.tied (k-1) t) ∨ (k+1 < j.s.Q ∧ ¬e.tied k t)) := by
  obtain ⟨one,side,off,no⟩ := q.open_side on lo hi act own gone calm
  refine ⟨one,?_⟩
  cases side
  · simp only [onward,Bool.false_eq_true,ite_false] at off
    refine .inl ⟨off,fun tie => no fun _ => ?_⟩
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    simp only [Nat.add_sub_cancel] at tie
    simp only [Support.walk,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    exact ⟨tie.1,joint_back.mp tie.2.2⟩
  simp only [onward,ite_true] at off
  refine .inr ⟨off,fun tie => no fun _ => ?_⟩
  simp only [Support.walk,ite_true]
  exact ⟨tie.2.1,joint_contact.mp tie.2.2⟩
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
