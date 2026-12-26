module

public import Middle22.ElderToll
public import Bind22.Tense
public import Bind22.FlankDawn
public import Mine.NearEdge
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

/-! A band that may reach an end of the row. The wall link says that the last pitch is there, and the pitch beyond the
wall counts as always present. Addresses of the row, and what a loss needs. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section
variable {s : Level} {S D : Type} {A : Scene s S D} {f : Gap15.Fields A} {x : ℤ} {j : Bool} {a b t u v : Time}

/-- The donor of a member has the next address, and that address is inside the colony. -/
theorem Restored.inward_w (r : Restored A x j u b v) (g : Ground A) (p : Protocol f)
    (test : FrontTests A x a t) (h : a < b) (k : b ≤ t) :
    innerAddr s ((atCell A ⟨x,b⟩).addr.val+sign j) := by
  have m : (atCell A ⟨x,b⟩).kind = .member := r.held _ ⟨le_rfl,r.ordered⟩
  obtain ⟨time,clean,side⟩ := past_ready test h k r.before.le r.short
  obtain ⟨latent,due,z,_,_⟩ := r.born.issued m p.heal
  have dim := preceding p.wait g clean latent due r.born.2.2.2 p.ratio
  obtain ⟨mark,addr,flight⟩ := p.marked_from_dim r.born m g time dim (side j) r.before.le
  have o := r.born.explainsAt
  simp only [Gap15.issuer,m,reduceCtorEq,ite_false] at o
  have adj := o.2.2.1
  rw [r.born.observed.1] at adj
  exact adj ▸ addr
end
end Gacs.Paper.Seventeen

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen Support
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b c g o s t u v w z E T : Time}
  {e : j.RecoveryWindow} {r : Rims j.s} {dir side : Bool}

/-- Members, with the two pitches beyond the ends of the row counted as present. -/
def WMem_w (e : j.RecoveryWindow) (x : ℤ) (z : ℝ) : Prop := e.Mem x z ∨ x = -1 ∨ x = j.s.Q

/-- Links, with the link at an end of the row read as "the end pitch is there". -/
def WTie_w (e : j.RecoveryWindow) (m : ℤ) (z : ℝ) : Prop :=
  if m = 0 then e.Mem 0 z else if m = j.s.Q then e.Mem ((j.s.Q:ℤ)-1) z else e.Tie m z

theorem wmem_iff_w (on : k < j.s.Q) : e.WMem_w (k:ℤ) (z:ℝ) ↔ member j.A (Seventeen.baseAt j.A e.y k) z := by
  unfold WMem_w
  rw [mem_iff]
  exact ⟨fun h => h.resolve_right (by omega),.inl⟩

/-- Pitch k is tied on the side, or the side is the wall. -/
def bound_w (e : j.RecoveryWindow) (k : ℕ) (side : Bool) (z : Time) : Prop :=
  onward j.s k side → member j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) z ∧
    j.contact (Seventeen.baseAt j.A e.y k) side z

theorem wtie_of_w (on : k < j.s.Q) : e.WTie_w (tieOf side k) (z:ℝ) ↔
    member j.A (Seventeen.baseAt j.A e.y k) z ∧ e.bound_w k side z := by
  unfold WTie_w bound_w
  cases side
  · simp only [tieOf,Bool.false_eq_true,ite_false,onward]
    rcases Nat.eq_zero_or_pos k with rfl|pos
    · simp only [Nat.cast_zero,ite_true,lt_irrefl,false_imp_iff,and_true]
      exact mem_iff (k:=0)
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    have := tie_of (e:=e) (dir:=false) (z:=z) pos
    simp only [tieOf,Bool.false_eq_true,ite_false] at this
    rw [this]
    exact ⟨fun h => ⟨h.1,fun _ => h.2⟩,fun h => ⟨h.1,h.2 pos⟩⟩
  simp only [tieOf,ite_true,onward]
  rw [ite_eq_right (by omega)]
  by_cases last : k+1 = j.s.Q
  · rw [ite_eq_left (by omega),show ((j.s.Q:ℤ)-1) = (k:ℤ) by omega,mem_iff]
    exact ⟨fun h => ⟨h,fun x => by omega⟩,fun h => h.1⟩
  rw [ite_eq_right (by omega)]
  have := tie_of (e:=e) (dir:=true) (k:=k) (z:=z)
  rcases Nat.eq_zero_or_pos k with rfl|pos
  · rw [tie_iff]
    simp only [Support.walk,ite_true]
    exact ⟨fun h => ⟨h.1,fun _ => ⟨h.2.1,joint_contact.mp h.2.2⟩⟩,
      fun h => ⟨h.1,(h.2 (by omega)).1,joint_contact.mpr (h.2 (by omega)).2⟩⟩
  have := this pos
  simp only [tieOf,ite_true] at this
  rw [this]
  exact ⟨fun h => ⟨h.1,fun _ => h.2⟩,fun h => ⟨h.1,h.2 (by omega)⟩⟩

theorem wtie_iff_w (on : k+1 < j.s.Q) : e.WTie_w ((k:ℤ)+1) (z:ℝ) ↔ e.tied k z := by
  unfold WTie_w
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact tie_iff

theorem wtie_zero_w : e.WTie_w 0 (z:ℝ) ↔ member j.A (Seventeen.baseAt j.A e.y 0) z := by
  unfold WTie_w
  rw [ite_eq_left rfl]
  exact mem_iff (k:=0)

theorem wtie_top_w (pos : 0 < j.s.Q) : e.WTie_w (j.s.Q:ℤ) (z:ℝ) ↔ member j.A (Seventeen.baseAt j.A e.y (j.s.Q-1)) z := by
  unfold WTie_w
  rw [ite_eq_right (by omega),ite_eq_left rfl,show ((j.s.Q:ℤ)-1) = ((j.s.Q-1:ℕ):ℤ) by omega]
  exact mem_iff

theorem beside_walk_w {x : ℤ} (off : onward j.s k dir) :
    near j.A (Seventeen.baseAt j.A x k) dir = Seventeen.baseAt j.A x (Support.walk dir k 1) := by
  cases dir
  · simp only [onward,Bool.false_eq_true,ite_false] at off
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    simp only [Support.walk,Bool.false_eq_true,ite_false,Nat.add_sub_cancel]
    exact prior_site j.A x n
  simp only [Support.walk,ite_true]
  exact forward_site j.A x k

theorem walk_on_w (on : k < j.s.Q) (off : onward j.s k dir) : Support.walk dir k 1 < j.s.Q := by
  cases dir <;> simp only [onward,Support.walk,Bool.false_eq_true,ite_false,ite_true] at off ⊢ <;> omega

/-- Fifty dwells before dawn. -/
def eve_w (j : Stage p d) (v : Time) : Time := v+51150*j.s.high

theorem eve_dawn_w (j : Stage p d) (v : Time) : eve_w j v ≤ dawn j v :=
  add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

theorem eve_of_near_w (h : e.CentreLoss r v T k t w) (near₀ : t ≤ z+46*j.s.high) : eve_w j v ≤ z := by
  refine le_of_add_le_add_right (a:=46*j.s.high) (le_trans ?_ (h.start.trans near₀))
  unfold dawn eve_w
  rw [add_assoc,←add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

section
variable (q : e.Urgent i v c b) (f : funded j.s) (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v))
  (Td : T ≤ dusk55 j v) (clean : j.Swept e.y r (eve_w j v) T)
include q f clear seen Td clean

/-- A member of the row carries the address of its pitch. -/
theorem Urgent.wall_addr_w (on : m < j.s.Q) (lo : eve_w j v ≤ z) (hi : z ≤ T)
    (live : member j.A (Seventeen.baseAt j.A e.y m) z) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) z)).addr.val = (m:ℤ) := by
  have zd := hi.trans Td
  have cv : c ≤ eve_w j v := le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (stride (show (0:Time) ≤ 51150 by norm_num) v)))) 
  by_cases band : r.L ≤ m ∧ m < r.R
  · exact q.swept_aligned f clean band.1 band.2
      (stride (by norm_num) v) (Td.trans (dusk_room55 j v)) ⟨lo,hi⟩ live
  have plant : e.heldFlanks r c z := fun n o u y => seen n o u ⟨y.1,y.2.trans zd⟩
  have main := q.held_standing clear (k:=m) ⟨on,by omega⟩
    ⟨cv.trans lo,(zd.trans (dusk_room55 j v)).trans q.room.le⟩ plant
  exact q.still_at f on main

/-- A member is at an end address exactly on the side where the row ends. -/
theorem Urgent.wall_inner_w (on : m < j.s.Q) (lo : eve_w j v ≤ z) (hi : z ≤ T)
    (live : member j.A (Seventeen.baseAt j.A e.y m) z) (dir : Bool) :
    ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) z)).toHead ↔ onward j.s m dir := by
  have addr := q.wall_addr_w f clear seen Td clean on lo hi live
  unfold endCell index
  change ¬((j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) z)).addr.val % (j.s.Q:ℤ) = _) ↔ _
  rw [addr,Int.emod_eq_of_lt (Int.natCast_nonneg m) (by omega)]
  cases dir
  · change ¬((m:ℤ) = 0) ↔ 0 < m
    omega
  change ¬((m:ℤ) = (j.s.Q:ℤ)-1) ↔ m+1 < j.s.Q
  omega

/-- A birth from a member is a birth from inside the row: the donor's address is inside the colony. So no condition on
arms beyond the end cells is needed. -/
theorem Urgent.grant_onward_w (on : m < j.s.Q) (lo : eve_w j v ≤ z) (hi : z ≤ T)
    (live : member j.A (Seventeen.baseAt j.A e.y m) z) {dir : Bool}
    (inn : innerAddr j.s ((atCell j.A ⟨Seventeen.baseAt j.A e.y m,z⟩).addr.val+sign dir)) : onward j.s m dir := by
  have addr := q.wall_addr_w f clear seen Td clean on lo hi live
  change innerAddr j.s ((j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) z)).addr.val+sign dir) at inn
  rw [addr] at inn
  unfold innerAddr at inn
  cases dir <;> simp only [onward,sign,Bool.false_eq_true,ite_false,ite_true] at inn ⊢ <;> omega
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.heldFlanks r c (dusk55 j v)) (Td : T ≤ dusk55 j v)
  (clean : j.Swept e.y r (eve_w j v) T)
  (calm : ∀ {k a t w}, r.L ≤ k → k < r.R → w ≤ T → ∀ h : e.Refill v k a t w, h.unforged)
include q f clear seen Td clean

/-- At its last read a lost member has a spent die timer and is open on a side where the row goes on. -/
theorem Urgent.wall_loss_ready_w (h : e.CentreLoss r v T k t w) :
    j.dieLeft (Seventeen.baseAt j.A e.y k) t = 1 ∧ ∃ side, onward j.s k side ∧ ¬e.bound_w k side t := by
  have on : k < j.s.Q := h.hi.trans_le r.inside
  have live := h.live
  have tT := h.act.before.le.trans h.stop
  have guard' := q.loss_test55 Td h ((stride (by norm_num) v).trans h.start) le_rfl
  have calm := h.calm
  have m : (j.readControl (Seventeen.baseAt j.A e.y k) t).center.2.kind = .member := live
  rcases departure (j.physical (atTime j.h t) _ _ h.act.called) m h.gone with fin|⟨die,one,why⟩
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
      onward j.s k side :=
    (q.wall_inner_w f clear seen Td clean on ((eve_dawn_w j v).trans h.start) tT live side).mp free'
  rcases why with ⟨side,blocked,bare,-⟩|⟨-,side,-,apart,bare⟩
  · have off := way side (fun x => Control.purge_member _ m bare (.inl ⟨m,x⟩))
    refine ⟨side,off,fun tie => ?_⟩
    obtain ⟨peer,meet⟩ := tie off
    exact blocked (backed_side guard' meet (by rw [beside_walk_w off]; exact peer))
  have off := way side (fun x => bare (.inl ⟨m,x⟩))
  refine ⟨side,off,fun tie => ?_⟩
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground guard' (tie off).2).1
  exact apart ⟨pair.1,pair.2⟩

include init big in
/-- A lost member had been there for 46 dwells. -/
theorem Urgent.wall_loss_held_w (h : e.CentreLoss r v T k t w) (near₀ : t ≤ z+46*j.s.high) (zt : z ≤ t) :
    member j.A (Seventeen.baseAt j.A e.y k) z := by
  by_contra no
  have on : k < j.s.Q := h.hi.trans_le r.inside
  have td := (h.act.before.le.trans h.stop).trans Td
  have low : v+45560*j.s.high ≤ z := by
    refine le_of_add_le_add_right (a:=46*j.s.high) (le_trans ?_ (h.start.trans near₀))
    unfold dawn
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨_,_,a,za,at₀,-,run,-,full⟩ := reborn f (q.early_tests on (td.trans (dusk_room55 j v)))
    (q.old_young55 f init big on td) h.live low zt no
  have := last_margin run full.ge (q.wall_loss_ready_w f clear seen Td clean h).1
  exact this.not_ge (near₀.trans (add_le_add za.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))

/-- Two dwells of links on every side where the row goes on give a whole die timer. -/
theorem Urgent.wall_price_w (on : k < j.s.Q) (mid : MemberRun j.A (Seventeen.baseAt j.A e.y k) a t)
    (lo : eve_w j v ≤ a) (hi : t ≤ T) (length : a+2*j.s.high ≤ t)
    (paired : ∀ w ∈ Set.Ico a t, ∀ s, onward j.s k s → j.contact (Seventeen.baseAt j.A e.y k) s w) :
    j.dieLeft (Seventeen.baseAt j.A e.y k) t = 264 := by
  obtain ⟨u,au,ut,_,seen'⟩ := mid.latest length
  have date : u ∈ Set.Icc a t := ⟨au,ut.le⟩
  refine reset_paid (j.physical (atTime j.h u) _ _ seen') (mid.live _ date)
    (mid.live _ ⟨mid.first,le_rfl⟩) ?_
  rintro ⟨dir,-,unpaired,bare⟩
  have off := (q.wall_inner_w f clear seen Td clean on (lo.trans au) (ut.le.trans hi) (mid.live _ date) dir).mp
    (fun x => bare (.inl ⟨mid.live _ date,x⟩))
  have edge := actual_pair (portal:=j.portal) (fun _ => rfl) j.ground (mid.tests _ date) (paired u ⟨au,ut⟩ dir off)
  exact unpaired edge.1

include init big in
/-- In every two of its last dwells it was once open on a side where the row goes on. -/
theorem Urgent.wall_loss_wide_w (h : e.CentreLoss r v T k t w)
    (near₀ : t ≤ z+46*j.s.high) (zt : z+2*j.s.high ≤ t) :
    ∃ o ∈ Set.Icc z (z+2*j.s.high), ∃ side, onward j.s k side ∧ ¬e.bound_w k side o := by
  by_contra! all
  have on : k < j.s.Q := h.hi.trans_le r.inside
  have tT := h.act.before.le.trans h.stop
  have low : v+45560*j.s.high ≤ z := by
    refine le_of_add_le_add_right (a:=46*j.s.high) (le_trans ?_ (h.start.trans near₀))
    unfold dawn
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) z t := ⟨j.ground,le_self_add.trans zt,
    fun o ho => q.wall_loss_held_w f init big clear seen Td clean h (near₀.trans (add_le_add_left ho.1 _)) ho.2,
    fun o ho => q.loss_test55 Td h (low.trans ho.1) ho.2⟩
  have full := q.wall_price_w f clear seen Td clean on (run.during le_rfl le_self_add zt) (eve_of_near_w h near₀)
    (zt.trans tT) le_rfl (fun o ho s off => (all o ⟨ho.1,ho.2.le⟩ s off off).2)
  have := last_margin (run.during le_self_add zt le_rfl) full.ge (q.wall_loss_ready_w f clear seen Td clean h).1
  exact this.not_ge (near₀.trans (add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))

omit clear seen Td clean in
include init big in
/-- A link on a side lasts while both members live. -/
theorem Urgent.wall_link_stays_w (on : k < j.s.Q) (off : onward j.s k side) (lo : dawn j v ≤ z) (zt : z ≤ t)
    (hi : t ≤ dusk55 j v) (own : ∀ o ∈ Set.Icc z t, member j.A (Seventeen.baseAt j.A e.y k) o)
    (peer : ∀ o ∈ Set.Icc z t, member j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) o)
    (link : j.contact (Seventeen.baseAt j.A e.y k) side z) : j.contact (Seventeen.baseAt j.A e.y k) side t := by
  cases side
  · simp only [onward,Bool.false_eq_true,ite_false] at off
    obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    simp only [Support.walk,Bool.false_eq_true,ite_false,Nat.add_sub_cancel] at peer
    exact joint_back.mp (q.link_stays55 f init big on lo zt hi peer own (joint_back.mpr link))
  simp only [onward,ite_true] at off
  simp only [Support.walk,ite_true] at peer
  exact joint_contact.mp (q.link_stays55 f init big off lo zt hi own peer (joint_contact.mpr link))

variable (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)

omit f clear seen Td clean q in
include calm in
/-- A refill lost by T is such a loss. -/
theorem wall_refill_loss_w (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ T) (h : e.Refill v k a t w) :
    e.CentreLoss r v T k t w :=
  ⟨kl,kr,h.act,h.run.live t ⟨h.run.first,le_rfl⟩,h.gone,h.after.le.trans h.run.first,hw,
    no_centreOrder (calm kl kr hw h t ⟨h.run.first,le_rfl⟩)⟩

omit clear seen clean in
include init big calm gd old in
/-- A band member away later was lost in between. -/
theorem Urgent.wall_loss_between_w (kl : r.L ≤ k) (kr : k < r.R) (lo : g ≤ z) (zo : z ≤ o)
    (hi : o ≤ T) (live : member j.A (Seventeen.baseAt j.A e.y k) z)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o) :
    ∃ t w, e.CentreLoss r v T k t w ∧ z < w ∧ w ≤ o ∧ ∀ y ∈ Set.Ico z w, member j.A (Seventeen.baseAt j.A e.y k) y := by
  obtain ⟨w,zw,wo,sw,dead,alive⟩ := firstExit (x:=Seventeen.baseAt j.A e.y k)
    (P:=fun z => (j.A.F z).kind = .member) j.ground.regular.right j.ground.regular.finite zo live gone
  have wT := wo.trans hi
  have wd := wT.trans Td
  have dz : dawn j v ≤ z := le_self_add.trans (gd.trans lo)
  by_cases org : e.original v k w
  · obtain ⟨t,act,mem⟩ := outgoing zw ((q.early_tests (kr.trans_le r.inside) (wd.trans (dusk_room55 j v))).check
      (.inl rfl) (((stride (by norm_num) v).trans dz).trans zw.le)
      le_rfl) sw (fun y h => alive y h.1 h.2)
    refine ⟨t,w,⟨kl,kr,act,mem,dead,?_,wT,old k t w kl kr (lo.trans_lt zw) wT org act⟩,zw,wo,
      fun y h => alive y h.1 h.2⟩
    exact (lt_of_add_lt_add_right (((gd.trans lo).trans_lt zw).trans act.short)).le
  obtain ⟨a,t,h⟩ := q.refill_of_fall f init big kr (wd.trans (dusk_room55 j v))
    ⟨sw,dead,z,dz,zw,fun y h => alive y h.1 h.2⟩ org
  exact ⟨t,w,wall_refill_loss_w calm kl kr wT h,zw,wo,fun y h => alive y h.1 h.2⟩

include init big calm gd old in
/-- A member not about to die lives 41 more dwells. -/
theorem Urgent.wall_lives_w (kl : r.L ≤ k) (kr : k < r.R) (lo : g ≤ z) (zo : z ≤ o)
    (hi : o ≤ T) (short : o < z+42*j.s.high) (live : member j.A (Seventeen.baseAt j.A e.y k) z)
    (awake : (j.cell (j.A.h (Seventeen.baseAt j.A e.y k) z)).2.death.dying = false) :
    member j.A (Seventeen.baseAt j.A e.y k) o := by
  by_contra no
  have on : k < j.s.Q := kr.trans_le r.inside
  obtain ⟨t,w,h,zw,wo,alive⟩ := q.wall_loss_between_w f init big Td calm gd old kl kr lo zo hi live no
  have wT := h.stop
  have paid := j.no_announcement awake
  have ready := (q.wall_loss_ready_w f clear seen Td clean h).1
  rcases le_total t z with l|l
  · have same : j.dieLeft (Seventeen.baseAt j.A e.y k) z = j.dieLeft (Seventeen.baseAt j.A e.y k) t := by
      unfold dieLeft; rw [h.act.held z l zw]
    omega
  have tw := h.act.before
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) z t := ⟨j.ground,l,
    fun y hy => alive y ⟨hy.1,hy.2.trans_lt tw⟩,
    fun y hy => (q.early_tests on ((wT.trans Td).trans (dusk_room55 j v))).check (.inl rfl)
      (((stride (by norm_num) v).trans (le_self_add.trans (gd.trans lo))).trans hy.1) (hy.2.trans tw.le)⟩
  have := j.depth_credit run ((tw.le.trans wo).trans_lt short)
  omega

omit clear clean in
include init big calm gd old in
/-- A member of the row that is there stays, unless it is a band member that is lost. -/
theorem Urgent.wall_stay_w (on : n < j.s.Q) (lo : g ≤ z) (hi : o ≤ T)
    (none : ∀ t w, e.CentreLoss r v T n t w → z < w → o < w)
    (live : member j.A (Seventeen.baseAt j.A e.y n) z) :
    ∀ y ∈ Set.Icc z o, member j.A (Seventeen.baseAt j.A e.y n) y := by
  intro y hy
  by_cases band : r.L ≤ n ∧ n < r.R
  · by_contra no
    obtain ⟨t,w,h,zw,wy,-⟩ := q.wall_loss_between_w f init big Td calm gd old band.1 band.2 lo hy.1 (hy.2.trans hi) live no
    exact (none t w h zw).not_ge (wy.trans hy.2)
  exact q.held_outer seen on (by omega) (le_self_add.trans (gd.trans (lo.trans hy.1))) ((hy.2.trans hi).trans Td)

omit clear clean in
include init big calm gd old in
/-- A broken tie is the loss of one of its two pitches. -/
theorem Urgent.wall_tie_cut_w (on : k+1 < j.s.Q) (lo : g ≤ z) (zo : z ≤ o)
    (hi : o ≤ T) (link : e.tied k z) (cut : ¬e.tied k o) :
    ∃ n t w, (n = k ∨ n = k+1) ∧ e.CentreLoss r v T n t w ∧ z < w ∧ w ≤ o := by
  by_contra! none
  have left := q.wall_stay_w f init big seen Td calm gd old (n:=k) (by omega) lo hi
    (fun t w h zw => none k t w (.inl rfl) h zw) link.1
  have right := q.wall_stay_w f init big seen Td calm gd old (n:=k+1) on lo hi
    (fun t w h zw => none (k+1) t w (.inr rfl) h zw) link.2.1
  exact cut ⟨left o ⟨zo,le_rfl⟩,right o ⟨zo,le_rfl⟩,
    q.link_stays55 f init big on (le_self_add.trans (gd.trans lo)) zo (hi.trans Td) left right link.2.2⟩

include init big calm gd old in
/-- A band member younger than six dwells is tied to a donor in the row that was there before it. -/
theorem Urgent.wall_birth_w (kr : k < r.R) (lo : g+20*j.s.high ≤ E) (hi : E ≤ T)
    (live : member j.A (Seventeen.baseAt j.A e.y k) E) (oE : o ≤ E) (young : E ≤ o+6*j.s.high)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o) :
    ∃ a ≤ E, (∀ z ∈ Set.Icc a E, member j.A (Seventeen.baseAt j.A e.y k) z) ∧
      (∃ u < a, ∀ z ∈ Set.Ico u a, ¬member j.A (Seventeen.baseAt j.A e.y k) z) ∧
      ∃ side, onward j.s k side ∧ j.contact (Seventeen.baseAt j.A e.y k) side E ∧
        ∃ u < a, ∀ z ∈ Set.Icc u E, member j.A (Seventeen.baseAt j.A e.y (Support.walk side k 1)) z := by
  have on : k < j.s.Q := kr.trans_le r.inside
  have low : g+14*j.s.high ≤ o := by
    refine le_of_add_le_add_right (a:=6*j.s.high) (le_trans (le_of_eq ?_) (lo.trans young))
    ring
  have base : v+45560*j.s.high ≤ g := (stride (by norm_num) v).trans (le_self_add.trans gd)
  have hi' := hi.trans Td
  have test := q.early_tests on (hi'.trans (dusk_room55 j v))
  have age := q.old_young55 f init big on hi'
  obtain ⟨dir,u,a,oa,aE,born,run,-,-⟩ := reborn f test age live (base.trans (le_self_add.trans low)) oE gone
  have new : member j.A (Seventeen.baseAt j.A e.y k) a := born.held _ ⟨le_rfl,aE⟩
  have latent := (born.born.issued new (j.protocol f).heal).1
  have away : ∀ z ∈ Set.Ico u a, ¬member j.A (Seventeen.baseAt j.A e.y k) z := by
    intro z hz m
    have same := born.born.2.2.2 z hz
    unfold member at m
    rw [same,latent] at m
    exact Kind.noConfusion m
  have ou : g+13*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) ((low.trans oa.le).trans born.short.le))
    ring
  have test' := tests_narrow test (base.trans (le_self_add.trans ou)) le_rfl
  obtain ⟨s,_,-,-,-,⟨-,u',u'a,au',give⟩,inn,meet⟩ := Entrance.before
    ⟨born.before,born.started,new,fun z z₀ z₁ => away z ⟨z₀,z₁⟩⟩ (j.protocol f) j.ground test' aE
    (young_narrow age (base.trans (le_self_add.trans ou)) le_rfl)
  obtain ⟨-,-,can,-,-⟩ := give.issued new (j.protocol f).heal
  have ou' : g+13*j.s.high ≤ u' := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) ((low.trans oa.le).trans au'.le))
    ring
  have early : g ≤ u' := le_self_add.trans ou'
  have quick : E < u'+42*j.s.high := by
    calc E ≤ o+6*j.s.high := young
      _ ≤ a+6*j.s.high := add_le_add_left oa.le _
      _ < u'+j.s.high+6*j.s.high := add_lt_add_left au' _
      _ = u'+7*j.s.high := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have da : dawn j v ≤ a := le_self_add.trans (gd.trans (early.trans u'a.le))
  have off : onward j.s k s := q.grant_onward_w f clear seen Td clean on ((eve_dawn_w j v).trans da) (aE.trans hi) new inn
  have on' := walk_on_w on off
  have eq := beside_walk_w (j:=j) (x:=e.y) off
  have keep : ∀ z ∈ Set.Icc u' E, member j.A (Seventeen.baseAt j.A e.y (Support.walk s k 1)) z := by
    intro z hz
    rw [eq] at can
    by_cases band : r.L ≤ Support.walk s k 1 ∧ Support.walk s k 1 < r.R
    · exact q.wall_lives_w f init big clear seen Td clean calm gd old band.1 band.2 early hz.1 (hz.2.trans hi)
        (hz.2.trans_lt quick) ((actor_kind _).symm.trans can.1) can.2.2.2.2.2.2.1
    exact q.held_outer seen on' (by omega) (le_self_add.trans (gd.trans (early.trans hz.1))) (hz.2.trans hi')
  refine ⟨a,aE,born.held,⟨u,born.before,away⟩,s,off,?_,u',u'a,keep⟩
  exact q.wall_link_stays_w f init big on off da aE hi' born.held
    (fun z h => keep z ⟨u'a.le.trans h.1,h.2⟩) meet
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
