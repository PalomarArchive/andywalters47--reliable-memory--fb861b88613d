module

public import Mine.FrameDates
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

/-! The columns outside the opening, from two dwells before X to the end of the slot. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b t X T : Time} {r : Rims j.s}

/-- The row of members gives each pitch its own address. -/
theorem placed_of_members {x : ℤ} (row : rowOn j.r j.h x t) (on : k < j.s.Q) :
    (stateRow j.r j.h x t k).addr.val = (k:ℤ) := by
  have num := (j.registered (x:=Nineteen.place j.s x k) (u:=t) (row.2.2 k on).2).2
  have tag := row.1.2 k on
  change 0 ≤ (stateRow j.r j.h x t k).addr.val ∧ (stateRow j.r j.h x t k).addr.val < _ at num
  exact (Int.emod_eq_of_lt num.1 num.2).symm.trans tag

/-- Before the capture the whole row is a settled one, and it is read clear of the end. -/
theorem Urgent.settled_back (q : e.Urgent i v a b) (back : e.u ≤ t+calendarWait*j.s.high) (stop : t ≤ e.u) :
    rowOn j.r j.h e.y t ∧ ∀ k < j.s.Q, (stateRow j.r j.h e.y t k).age.on+4*j.s.Q < j.s.U := by
  have row := settled_row q.core.size q.first back stop
  refine ⟨row,fun k on => ?_⟩
  have wait : e.u ≤ t+settleSpan j.s := by
    refine back.trans (add_le_add_right ?_ _)
    unfold settleSpan
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact_mod_cast wait_met q.core.size
  have low := q.first.young i q.core t stop wait
  change (stateRow j.r j.h e.y t i).age.on+6*j.s.Q < j.s.U at low
  have h := Nat.lt_of_succ_lt q.core.inner.2
  have n := pitch_distanceOn (n:=j.s.Q) row.2.1 h k on (by omega) (by omega)
  omega

/-- What is known of an outer column at one date. -/
structure Kept (e : j.RecoveryWindow) (k : ℕ) (t : Time) : Prop where
  live : member j.A (baseAt j.A e.y k) t
  test : guard j.M j.h (baseAt j.A e.y k) t true
  seat : (plate j e.y t k).addr.val = (k:ℤ)
  top : (plate j e.y t k).age.on+4*j.s.Q < j.s.U
  calm : serene (plate j e.y t k)

/-- Such a pitch carries no mark in the last 2Q ages. -/
theorem Kept.dry {e : j.RecoveryWindow} (h : Kept e k t) :
    ¬((j.fields.repair (j.h (Nineteen.place j.s e.y k) t)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Nineteen.place j.s e.y k) t)).age.val) := by
  rintro ⟨mark,high⟩
  have same : (j.fields.repair (j.h (Nineteen.place j.s e.y k) t)).age.val = (plate j e.y t k).age.val :=
    congrArg (fun c => c.age.val) (j.fields.actor (j.h (Nineteen.place j.s e.y k) t))
  have flag : (plate j e.y t k).doomed = true :=
    (congrArg (fun c => c.doomed) (j.fields.actor (j.h (Nineteen.place j.s e.y k) t))).symm.trans mark
  rcases h.calm with still|⟨_,bare⟩
  · have top := h.top
    rw [on_still still] at top
    omega
  exact Bool.false_ne_true (bare.symm.trans flag)

/-- Before the landing the date is before the capture, inside the settled wait. -/
theorem Urgent.early_date (q : e.Urgent i v a b) (c : Calendar e v b X) (from₀ : X ≤ t+2*j.s.high)
    (early : t < a) : t ≤ e.u ∧ e.u ≤ t+6*j.s.high := by
  have H := high_pos j
  have near := q.land.near
  have st := q.land.starts
  have eq : b = e.u := by
    by_contra ne
    have := c.land (lt_of_le_of_ne st (Ne.symm ne))
    have near := congrArg NNReal.toReal near
    rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H early; push_cast at *; linarith
  have seen := c.seen
  refine ⟨early.le.trans (eq ▸ le_self_add.trans near.le),?_⟩
  rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith

theorem Urgent.kept (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (fl : flank (j:=j) r k) (from₀ : X ≤ t+2*j.s.high) (stop : t ≤ T) : Kept e k t := by
  have ev : t ≤ e.v := stop.trans (last.trans q.room.le)
  rcases le_or_gt a t with now|early
  · have run := q.standing cover fl ⟨now,ev⟩ (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩)
    exact ⟨run.live t ⟨now,le_rfl⟩,run.tests t ⟨now,le_rfl⟩,q.still_at f fl.1 run,
      q.long_young cover fl ⟨now,ev⟩ (stop.trans last) (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩),
      q.exterior_calm cover fl ⟨now,ev⟩ (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩)⟩
  obtain ⟨old,back⟩ := q.early_date c from₀ early
  obtain ⟨row,low⟩ := q.settled_back (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old
  refine ⟨(row.2.2 k fl.1).2,?_,placed_of_members row fl.1,low k fl.1,(row.2.2 k fl.1).1.2⟩
  refine early_test f q.core.size q.first q.hit fl.1 (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) ev fun y u hit side _ _ _ => ?_
  exact (cover k fl.1 fl.2).2.1 ⟨y,u,hit,side⟩

theorem Urgent.kept_joint (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (on : k+1 < j.s.Q) (out : k+1 < r.L ∨ r.R ≤ k) (from₀ : X ≤ t+2*j.s.high) (stop : t ≤ T) :
    joint j.A e.y t k := by
  rcases le_or_gt a t with now|early
  · exact q.ridge_joint f cover on out ⟨now,stop.trans (last.trans q.room.le)⟩
      (fun n g w h => seen n g w ⟨h.1,h.2.trans stop⟩)
  obtain ⟨old,back⟩ := q.early_date c from₀ early
  exact (q.settled_back (back.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (by norm_num [calendarWait]) zero_le) _)) old).1.1.1.2 k on
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
