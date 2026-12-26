module

public import Bind22.AgeSeedA
public import Bind22.EarlyHomeA
public import Bind22.WallDeep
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

/-! Own members of the row before dawn. A birth of an own member has an own donor inside the row. When the donor is
sore, its stored depth is above 21, so 21 reads lead back along linked cells of the row. While the cells are members
their index is their pitch and their ages move by a step; a cell that is not a member, or a change of kind, is met
only at a boundary age. The walk meets a pitch that is not sore within 20 pitches. -/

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

/-- A member of our colony at pitch k. -/
def Own_w (e : j.RecoveryWindow) (k : ℕ) (t : Time) : Prop :=
  belonging j.A e.y (Seventeen.baseAt j.A e.y k) t

/-- The cell of pitch m carries the index m. -/
def Idx_w (e : j.RecoveryWindow) (m : ℕ) (t : Time) : Prop :=
  index (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩).toHead = (m:ℤ)

theorem own_iff_w : e.Own_w k t ↔ member j.A (Seventeen.baseAt j.A e.y k) t ∧ e.Idx_w k t := by
  have pos : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  constructor
  · rintro ⟨h,m⟩
    have pl := member_place (legal_spot j (Seventeen.baseAt j.A e.y k) t) m
    change (e.y+(k:ℤ)*j.s.B) - (spot j (Seventeen.baseAt j.A e.y k) t).addr.val*j.s.B = e.y at h
    refine ⟨m,?_⟩
    change place (spot j (Seventeen.baseAt j.A e.y k) t) = k
    rw [pl.2.2]
    exact mul_right_cancel₀ pos (by linarith)
  rintro ⟨m,ix⟩
  have pl := member_place (legal_spot j (Seventeen.baseAt j.A e.y k) t) m
  refine ⟨?_,m⟩
  change (e.y+(k:ℤ)*j.s.B) - (spot j (Seventeen.baseAt j.A e.y k) t).addr.val*j.s.B = e.y
  change place (spot j (Seventeen.baseAt j.A e.y k) t) = k at ix
  rw [←pl.2.2,ix]
  ring

theorem idx_onward_w (on : m < j.s.Q) (h : e.Idx_w m t)
    (ne : ¬endCell dir (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩).toHead) : onward j.s m dir := by
  unfold endCell endAddr at ne
  rw [h] at ne
  cases dir
  · simp only [onward,Bool.false_eq_true,ite_false] at ne ⊢
    omega
  simp only [ite_true] at ne
  change m+1 < j.s.Q
  have : m+1 ≠ j.s.Q := fun h => ne (by rw [←h]; push_cast; ring)
  omega

/-- The index goes with the pitch along a link. -/
theorem idx_side_w (h : e.Idx_w m t) (off : onward j.s m dir)
    (kin : siblings (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩)
      (atCell j.A ⟨Seventeen.baseAt j.A e.y (Support.walk dir m 1),t⟩) dir)
    (ne : ¬endCell dir (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩).toHead) :
    e.Idx_w (Support.walk dir m 1) t ∧
      place (spot j (Seventeen.baseAt j.A e.y (Support.walk dir m 1)) t) =
        place (spot j (Seventeen.baseAt j.A e.y m) t)+sign dir := by
  have step : index (atCell j.A ⟨Seventeen.baseAt j.A e.y (Support.walk dir m 1),t⟩).toHead =
      index (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩).toHead + sign dir := by
    rcases kin.2.2.1 with k|k
    · exact (Twelve.boundary dir _ _ k.2.1).mpr ne
    exact k.address
  refine ⟨?_,step⟩
  unfold Idx_w at h ⊢
  rw [step,h]
  cases dir <;> simp only [onward,Support.walk,sign,Bool.false_eq_true,ite_false,ite_true] at off ⊢ <;> omega

/-- The turn, stored age zero, within n steps makes the age safe. -/
theorem edge_safe_w {A B : ℕ} (win : Gacs.Paper.Frontier.Shift.back = 0 ∨ Gacs.Paper.Frontier.Shift.late j.s)
    (room : 4*j.s.Q < j.s.U) (h : A = Gacs.Paper.Frontier.Shift.back % j.s.U) (rr : round j.s.U n A B) :
    Safe_w j.s (n+1) B := by
  refine ⟨A,?_,rr.mono (by omega)⟩
  rcases win with still|late
  · rw [h,still,Nat.zero_mod]; omega
  have l : Gacs.Paper.Frontier.Shift.back = j.s.U-1-j.s.process := late
  have st := stages j.s
  have wide : 4*j.s.Q ≤ j.s.process := by
    have k := j.s.plan.positive
    have big := j.s.plan.large
    have q : 0 < j.s.next.P := (Eleven.lengths j.s.plan (j.s.n+1)).2.2.1
    have a : 4 ≤ j.s.plan.K*j.s.plan.R*j.s.next.P := by
      calc 4 ≤ 1*j.s.plan.R*1 := by omega
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ k) q
    exact (Nat.mul_le_mul_right j.s.Q a).trans
      (show j.s.plan.K*j.s.plan.R*j.s.next.P*j.s.Q ≤ j.s.process from le_add_self)
  rw [h,l,Nat.mod_eq_of_lt (by omega)]
  omega

section
variable (q : e.Urgent i v c b) (f : funded j.s)
include q f

/-- An own member stays own while it stands. -/
theorem Urgent.own_move_w {α β : Time} (on : k < j.s.Q) (lo : v+24*j.s.high ≤ α) (l : α ≤ β)
    (short : β < α+88*j.s.high) (hi : β ≤ v+60000000*j.s.high)
    (first : member j.A (Seventeen.baseAt j.A e.y k) α) (last : member j.A (Seventeen.baseAt j.A e.y k) β) :
    e.Own_w k α ↔ e.Own_w k β := by
  have test := first_tests q.hit q.room on hi
  have all := q.early_conv_w on lo l short hi first last
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) α β :=
    ⟨j.ground,l,all,fun w h => test.check (.inl rfl) ((stride (by norm_num) v).trans (lo.trans h.1)) h.2⟩
  have keep := j.stored f run l le_rfl
  have same : e.Idx_w k α ↔ e.Idx_w k β := by
    unfold Idx_w index
    change (((j.markAt (Seventeen.baseAt j.A e.y k) α).addr:ℤ)) % _ = _ ↔
      (((j.markAt (Seventeen.baseAt j.A e.y k) β).addr:ℤ)) % _ = _
    rw [keep]
  rw [own_iff_w,own_iff_w,same]
  exact ⟨fun h => ⟨last,h.2⟩,fun h => ⟨first,h.2⟩⟩

/-- The donor of an own newborn is an own member inside the row. -/
theorem Urgent.own_donor_w (on : k < j.s.Q) (early : v+26*j.s.high ≤ x) (last : x ≤ v+60000000*j.s.high)
    (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) (own : e.Own_w k x) :
    onward j.s k dir ∧ e.Own_w (Support.walk dir k 1) u := by
  have pos : (j.s.B:ℤ) ≠ 0 := by exact_mod_cast (limits j.s).2.1.ne'
  obtain ⟨-,don,-⟩ := q.birth_donor_w f on early last born
  rw [own.1] at don
  have step : near j.A (Seventeen.baseAt j.A e.y k) dir =
      if dir then e.y+(k:ℤ)*j.s.B+j.s.B else e.y+(k:ℤ)*j.s.B-j.s.B := rfl
  have pl := member_place (legal_spot j (near j.A (Seventeen.baseAt j.A e.y k) dir) u) don.2
  have h := don.1
  change near j.A (Seventeen.baseAt j.A e.y k) dir -
    (spot j (near j.A (Seventeen.baseAt j.A e.y k) dir) u).addr.val*j.s.B = e.y at h
  generalize (spot j (near j.A (Seventeen.baseAt j.A e.y k) dir) u).addr.val = ad at pl h
  rw [step] at h
  have off : onward j.s k dir := by
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at h
      have : ad = (k:ℤ)-1 :=
        mul_right_cancel₀ pos (by linarith)
      simp only [onward,Bool.false_eq_true,ite_false]
      omega
    simp only [ite_true] at h
    have : ad = (k:ℤ)+1 :=
      mul_right_cancel₀ pos (by linarith)
    simp only [onward,ite_true]
    omega
  rw [beside_walk_w off] at don
  exact ⟨off,don⟩

/-- One read back along the stored depth, from a member with its own index. -/
theorem Urgent.reach_step_w (on : m < j.s.Q) (lo : v+24*j.s.high ≤ t) (hi : t ≤ v+60000000*j.s.high)
    (mem : member j.A (Seventeen.baseAt j.A e.y m) t) (ix : e.Idx_w m t)
    (deep : n+1 < depthAt j.A (Seventeen.baseAt j.A e.y m) t dir) :
    ∃ u, u < t ∧ t < u+2*j.s.high ∧
      ((∃ A, A = Gacs.Paper.Frontier.Shift.back % j.s.U ∧ round j.s.U 2 (spot j (Seventeen.baseAt j.A e.y m) t).age.on A) ∨
       (onward j.s m dir ∧ member j.A (Seventeen.baseAt j.A e.y (Support.walk dir m 1)) u ∧
        e.Idx_w (Support.walk dir m 1) u ∧
        n < depthAt j.A (Seventeen.baseAt j.A e.y (Support.walk dir m 1)) u dir ∧
        round j.s.U 2 (spot j (Seventeen.baseAt j.A e.y m) t).age.on
          (spot j (Seventeen.baseAt j.A e.y (Support.walk dir m 1)) u).age.on)) := by
  have test := first_tests q.hit q.room on hi
  have warm : j.A.M.P.upper ≤ t := by
    refine le_trans ?_ (le_add_self.trans lo)
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have act : (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩).kind.live := by
    change (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) t)).kind.live
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y m) t)).kind = .member from mem]
    trivial
  obtain ⟨u,ut,tu,made,far,sib,ne⟩ := Seventeen.watched (n:=n) j.ground (actualStrict j).watch
    (Support.inspect test ((stride (by norm_num) v).trans lo) le_rfl) act warm deep
  refine ⟨u,ut,tu,?_⟩
  rcases (j.protocol f).table.switch _ _ (Gap15.Table.vertical made sib.1 act) with same|fin
  swap
  · left
    have z : (spot j (Seventeen.baseAt j.A e.y m) t).age.val = 0 := (Fifteen.finish_survives fin act).2.1
    have z' : (spot j (Seventeen.baseAt j.A e.y m) t).age.on = Gacs.Paper.Frontier.Shift.back % j.s.U := by
      rw [on_mod,z,Nat.zero_add]
    exact ⟨_,z',.inl ⟨by omega,by omega⟩⟩
  have mu : member j.A (Seventeen.baseAt j.A e.y m) u := same.1.trans mem
  have ixu : e.Idx_w m u := by
    unfold Idx_w
    rw [index_kept (j.protocol f).table act sib.1 made]
    exact ix
  have move := j.unit_on (j.physical (atTime j.h u) (Seventeen.baseAt j.A e.y m) _ made) mu mem
  change |offset (spot j (Seventeen.baseAt j.A e.y m) u).age (spot j (Seventeen.baseAt j.A e.y m) t).age| ≤ 1
    at move
  have v₀ := Stage.near_on move
  have off := idx_onward_w on ixu ne
  rw [beside_walk_w off] at sib far
  obtain ⟨ixn,step⟩ := idx_side_w ixu off sib ne
  have sib' : siblings (spot j (Seventeen.baseAt j.A e.y m) u)
    (spot j (Seventeen.baseAt j.A e.y (Support.walk dir m 1)) u) dir := sib
  have h₀ := Stage.near_on (sibling_offset sib')
  by_cases mn : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir m 1)) u
  · right
    exact ⟨off,mn,ixn,far,by unfold round; omega⟩
  left
  have old := (mixed_ages (legal_spot j _ u) (legal_spot j _ u) sib' step mu mn).1
  have z' : (spot j (Seventeen.baseAt j.A e.y m) u).age.on = Gacs.Paper.Frontier.Shift.back % j.s.U := by
    rw [on_mod,old,Nat.zero_add]
  exact ⟨_,z',by unfold round; omega⟩

/-- i reads back: a boundary age within 2i steps, or a member i pitches on with its own index. -/
theorem Urgent.reach_walk_w (on : m < j.s.Q) (lo : v+70*j.s.high ≤ t) (hi : t ≤ v+60000000*j.s.high)
    (mem : member j.A (Seventeen.baseAt j.A e.y m) t) (ix : e.Idx_w m t)
    (deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y m) t dir) : ∀ i, i ≤ 21 →
    (∃ A, A = Gacs.Paper.Frontier.Shift.back % j.s.U ∧ round j.s.U (2*i) (spot j (Seventeen.baseAt j.A e.y m) t).age.on A) ∨
    (roomy_w j.s m dir i ∧ ∃ u, u ≤ t ∧ t ≤ u+(i:Time)*(2*j.s.high) ∧
      member j.A (Seventeen.baseAt j.A e.y (Support.walk dir m i)) u ∧
      round j.s.U (2*i) (spot j (Seventeen.baseAt j.A e.y m) t).age.on
        (spot j (Seventeen.baseAt j.A e.y (Support.walk dir m i)) u).age.on ∧
      e.Idx_w (Support.walk dir m i) u ∧ 21 < depthAt j.A (Seventeen.baseAt j.A e.y (Support.walk dir m i)) u dir+i) := by
  intro i
  induction i with
  | zero =>
    intro _
    right
    have w0 : Support.walk dir m 0 = m := by cases dir <;> simp [Support.walk]
    rw [w0]
    refine ⟨by cases dir <;> simp only [roomy_w,Bool.false_eq_true,ite_false,ite_true] <;> omega,t,le_rfl,
      by simp,mem,.inl ⟨by omega,by omega⟩,ix,by omega⟩
  | succ i ih =>
    intro le
    rcases ih (by omega) with edge|⟨room,u,ut,tu,mu,rr,ixu,du⟩
    · left
      obtain ⟨A,hA,rA⟩ := edge
      exact ⟨A,hA,rA.mono (by omega)⟩
    have span : (i:Time)*(2*j.s.high) ≤ 42*j.s.high := by
      have : (i:Time) ≤ 21 := by exact_mod_cast (by omega : i ≤ 21)
      calc (i:Time)*(2*j.s.high) ≤ 21*(2*j.s.high) := mul_le_mul_of_nonneg_right this zero_le
        _ = _ := by ring
    have ulo : v+24*j.s.high ≤ u := by
      refine le_of_add_le_add_right (a:=42*j.s.high) (le_trans ?_ (lo.trans (tu.trans (add_le_add_right span _))))
      rw [add_assoc,←add_mul]
      exact stride (by norm_num) v
    have onu : Support.walk dir m i < j.s.Q := by
      cases dir <;> simp only [roomy_w,Support.walk,Bool.false_eq_true,ite_false,ite_true] at room ⊢ <;> omega
    obtain ⟨w,wu,uw,next⟩ := q.reach_step_w f (n:=20-i) (dir:=dir) onu ulo (ut.trans hi) mu ixu (by omega)
    have ageU := (on_lt (spot j (Seventeen.baseAt j.A e.y (Support.walk dir m i)) u).age)
    rcases next with ⟨A,hA,rA⟩|⟨off,mw,ixw,dw,rw'⟩
    · left
      have hA' : A < j.s.U := by rw [hA]; exact Nat.mod_lt _ (by have := Fifteen.long_age j.s; omega)
      exact ⟨A,hA,(rr.trans (on_lt (spot j _ t).age) ageU hA' rA).mono (by omega)⟩
    right
    have w1 : Support.walk dir (Support.walk dir m i) 1 = Support.walk dir m (i+1) := by
      cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] <;> omega
    rw [w1] at mw ixw dw rw'
    refine ⟨?_,w,wu.le.trans ut,?_,mw,(rr.trans (on_lt (spot j _ t).age) ageU (on_lt (spot j _ w).age) rw').mono
      (by omega),ixw,by omega⟩
    · cases dir <;> simp only [roomy_w,onward,Support.walk,Bool.false_eq_true,ite_false,ite_true] at room off ⊢ <;>
        omega
    calc t ≤ u+(i:Time)*(2*j.s.high) := tu
      _ ≤ w+2*j.s.high+(i:Time)*(2*j.s.high) := add_le_add_left uw.le _
      _ = _ := by push_cast; ring
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) {lo hi : ℕ}
include q f

/-- The birth of an own member from a sore donor: the newborn is within 60 steps of a boundary age, or of the age,
less than 60 dwells before, of an own member of the first pitch behind the donor that is not sore or is a flank. -/
theorem Urgent.own_reach_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi)
    (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2)
    (kl : lo ≤ k) (kh : k ≤ hi) (inside : if dir then k < hi else lo < k) (x0 : v+140*j.s.high ≤ x)
    (xd : x ≤ dawn j v) (born : Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) (own : e.Own_w k x)
    (sd : e.sore (Support.walk dir k 1)) (nfl : ¬flank (j:=j) r (Support.walk dir k 1)) :
    Safe_w j.s 60 (spot j (Seventeen.baseAt j.A e.y k) x).age.on ∨
    ∃ m y, lo ≤ m ∧ m ≤ hi ∧ (if dir then k+2 ≤ m else m+2 ≤ k) ∧ (¬e.sore m ∨ flank (j:=j) r m) ∧
      (∀ l, (if dir then k < l ∧ l < m else m < l ∧ l < k) → e.sore l ∧ ¬flank (j:=j) r l) ∧
      y < x ∧ x ≤ y+60*j.s.high ∧ e.Own_w m y ∧
      round j.s.U 60 (spot j (Seventeen.baseAt j.A e.y m) y).age.on
        (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have on : k < j.s.Q := by omega
  have x6 : x ≤ v+60000000*j.s.high := xd.trans (stride (by norm_num) v)
  obtain ⟨off,downer⟩ := q.own_donor_w f on ((stride (by norm_num) v).trans x0) x6 born own
  have on' := walk_on_w on off
  have ux := born.before
  have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,born.ordered⟩
  have room : 4*j.s.Q < j.s.U := by
    have young := q.initial_age ⟨le_self_add.trans q.land.near.le,le_rfl⟩ on
    omega
  have x23 : v+23*j.s.high < x := lt_of_lt_of_le
    (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num : (23:Time) < 140) pos) _) x0
  obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) (first_tests q.hit q.room on x6) x23 le_rfl
  obtain ⟨-,-,can,wish,-⟩ := born.born.issued new (j.protocol f).heal
  rw [beside_walk_w off] at prun meet can wish
  have u139 : v+139*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) (x0.trans born.short.le))
    ring
  have there : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u := (own_iff_w.mp downer).1
  have act : (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind.live := by
    rw [show (j.A.F (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).kind = .member from there]; trivial
  have u6 := ux.le.trans x6
  obtain ⟨s',su,us,made⟩ := recent_input j.ground
    (Support.inspect (first_tests q.hit q.room on' u6) ((stride (by norm_num) v).trans u139) le_rfl) act (by
      refine le_trans ?_ (le_add_self.trans u139)
      exact le_mul_of_one_le_left zero_le (by norm_num))
  have rule : Control.Follows (j.readControl (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s')
    (j.cell (j.A.h (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) u)).2 := j.physical (atTime j.A.h s') _ _ made
  have ann := wish_read rule (by
    intro no
    exact Kind.noConfusion ((show Kind.member = Kind.vac from there.symm.trans no))) wish
  have deep : 21 < depthAt j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s' dir := by
    have := ann.2.1
    rw [Bool.not_not] at this
    exact this
  have ms : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s' := ann.1.2.1
  have s137 : v+137*j.s.high ≤ s' := by
    refine le_of_add_le_add_right (a:=2*j.s.high) (le_trans (le_of_eq ?_) (u139.trans us.le))
    ring
  have s24 : v+24*j.s.high ≤ s' := (stride (by norm_num) v).trans s137
  have s70 : v+70*j.s.high ≤ s' := (stride (by norm_num) v).trans s137
  have xs3 : x < s'+3*j.s.high := by
    calc x < u+j.s.high := born.short
      _ ≤ s'+2*j.s.high+j.s.high := add_le_add_left us.le _
      _ = _ := by ring
  have dx : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x := prun.live x ⟨ux.le,le_rfl⟩
  have ixs : e.Idx_w (Support.walk dir k 1) s' :=
    (own_iff_w.mp ((q.own_move_w f on' s24 su.le
      (us.trans_le (stride (by norm_num) s')) u6 ms there).mpr downer)).2
  have r1 := q.early_steady_w on' s24 su.le us.le u6 ms there
  have r2 := q.early_steady_w on' (s24.trans su.le) ux.le
    (born.short.le.trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _)) x6 there dx
  have sibk : siblings (spot j (Seventeen.baseAt j.A e.y k) x)
    (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x) dir := meet
  have h₀ := Stage.near_on (sibling_offset sibk)
  have ageK := (on_lt (spot j (Seventeen.baseAt j.A e.y k) x).age)
  have ageS := (on_lt (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s').age)
  have r13 : round j.s.U 13 (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s').age.on
      (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
    have r12 := r1.trans ageS (on_lt (spot j _ u).age) (on_lt (spot j _ x).age) r2
    refine r12.trans ageS (on_lt (spot j _ x).age) ageK (m:=1) ?_
    unfold round; omega
  have walk := q.reach_walk_w f (dir:=dir) on' s70 ((su.le.trans ux.le).trans x6) ms ixs deep
  have edge : ∀ i ≤ 21, (∃ A, A = Gacs.Paper.Frontier.Shift.back % j.s.U ∧
      round j.s.U (2*i) (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) s').age.on A) →
      Safe_w j.s 60 (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
    rintro i le ⟨A,hA,rA⟩
    have hA' : A < j.s.U := by rw [hA]; exact Nat.mod_lt _ (by have := Fifteen.long_age j.s; omega)
    exact (edge_safe_w q.window room hA ((rA.symm.trans hA' ageS ageK r13))).mono (by omega)
  let P : ℕ → Prop := fun i => i ≤ 20 ∧ (¬e.sore (Support.walk dir (Support.walk dir k 1) i) ∨
    flank (j:=j) r (Support.walk dir (Support.walk dir k 1) i))
  by_cases ex : ∃ i, P i
  swap
  · left
    rcases walk 20 (by norm_num) with ed|⟨rm,-⟩
    · exact edge 20 (by norm_num) ed
    exfalso
    have far : e.sore (Support.walk dir (Support.walk dir k 1) 20) := by
      by_contra no
      exact ex ⟨20,le_rfl,.inl no⟩
    cases dir
    · simp only [roomy_w,Support.walk,Bool.false_eq_true,ite_false] at rm far sd
      have := sore_span close far sd
      omega
    simp only [roomy_w,Support.walk,ite_true] at rm far sd
    have := sore_span close sd far
    omega
  have least := @Nat.find_min _ _ ex
  obtain ⟨i20,good⟩ := Nat.find_spec ex
  generalize Nat.find ex = i at least i20 good
  have i1 : 1 ≤ i := by
    by_contra no
    obtain rfl : i = 0 := by omega
    have w0 : Support.walk dir (Support.walk dir k 1) 0 = Support.walk dir k 1 := by
      cases dir <;> simp [Support.walk]
    rw [w0] at good
    rcases good with g|g
    · exact g sd
    exact nfl g
  rcases walk i (by omega) with ed|⟨rm,y,ys,sy,my,ry,ixy,-⟩
  · exact .inl (edge i (by omega) ed)
  right
  have bad : ∀ i', i' < i → e.sore (Support.walk dir (Support.walk dir k 1) i') ∧
      ¬flank (j:=j) r (Support.walk dir (Support.walk dir k 1) i') := by
    intro i' lt
    have := least lt
    simp only [P,not_and,not_or,not_not] at this
    exact this (by omega)
  have inrange : lo ≤ Support.walk dir (Support.walk dir k 1) i ∧ Support.walk dir (Support.walk dir k 1) i ≤ hi := by
    by_contra out
    cases dir
    · simp only [roomy_w,onward,Support.walk,Bool.false_eq_true,ite_false] at rm off out bad inside
      rcases endL with z|fl
      · omega
      have := (bad (k-1-lo) (by omega)).2
      rw [show k-1-(k-1-lo) = lo by omega] at this
      exact this fl
    simp only [roomy_w,onward,Support.walk,ite_true] at rm off out bad inside
    rcases endR with z|fl
    · omega
    have := (bad (hi-(k+1)) (by omega)).2
    rw [show k+1+(hi-(k+1)) = hi by omega] at this
    exact this fl
  have span : (i:Time)*(2*j.s.high) ≤ 40*j.s.high := by
    have : (i:Time) ≤ 20 := by exact_mod_cast i20
    calc (i:Time)*(2*j.s.high) ≤ 20*(2*j.s.high) := mul_le_mul_of_nonneg_right this zero_le
      _ = _ := by ring
  refine ⟨_,y,inrange.1,inrange.2,?_,good,?_,lt_of_le_of_lt ys (su.trans ux),?_,own_iff_w.mpr ⟨my,ixy⟩,?_⟩
  · cases dir <;> simp only [roomy_w,onward,Support.walk,Bool.false_eq_true,ite_false,ite_true] at rm off ⊢ <;> omega
  · intro l hl
    cases dir
    · simp only [roomy_w,onward,Support.walk,Bool.false_eq_true,ite_false] at rm off hl bad ⊢
      have := bad (k-1-l) (by omega)
      rwa [show k-1-(k-1-l) = l by omega] at this
    simp only [roomy_w,onward,Support.walk,ite_true] at rm off hl bad ⊢
    have := bad (l-(k+1)) (by omega)
    rwa [show k+1+(l-(k+1)) = l by omega] at this
  · calc x ≤ s'+3*j.s.high := xs3.le
      _ ≤ y+(i:Time)*(2*j.s.high)+3*j.s.high := add_le_add_left sy _
      _ ≤ y+40*j.s.high+3*j.s.high := add_le_add_left (add_le_add_right span _) _
      _ = y+43*j.s.high := by ring
      _ ≤ _ := stride (by norm_num) y
  exact ((ry.symm.trans (on_lt (spot j _ y).age) ageS ageK r13)).mono (by omega)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
