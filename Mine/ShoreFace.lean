module

public import Mine.ShoreHome
public import Mine.WideFace
public import Mine.WideClean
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

/-! The frame of an opening and the first face test, for openings that keep only three pitches clear of
each end. The whole row, ends included, is unmarked before the strike, and no paid mark enters through an end. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open Chain Gap15 LipCount
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {e : j.RecoveryWindow} {i k : ℕ}
  {v a b t u w X T : Time} {r : Rims j.s}

/-- Shortly before the strike every pitch of the row is unmarked, the end cells included. -/
theorem Urgent.row_cold (q : e.Urgent i v a b) (f : funded j.s) (c : Calendar e v b X)
    (wide : 900000000000 ≤ j.s.Q) (on : k < j.s.Q) (date : e.u ≤ t+6*j.s.high) (stop : t ≤ X) :
    (plate j e.y t k).frozen.val = 0 := by
  have H := high_pos j
  obtain ⟨z,eq⟩ : ∃ z : Time, z+900000000000*j.s.high = e.u :=
    ⟨e.u-settleSpan j.s,by rw [←settle_full j.s wide]; exact tsub_add_cancel_of_le (settled_first q.first)⟩
  have room : z+2817*j.s.high < t := by
    have eq := congrArg NNReal.toReal eq
    rw [←NNReal.coe_lt_coe] at H ⊢
    rw [←NNReal.coe_le_coe] at date
    push_cast at *
    linarith
  have zX : z ≤ X := le_self_add.trans (room.le.trans stop)
  have Xv : X ≤ e.v := c.before.le.trans (le_self_add.trans q.room.le)
  have test (x : ℤ) (near : j.rim e.y x) (w) (date : w ∈ Set.Icc z X) : guard j.M j.h x w true := by
    obtain ⟨k,on,near⟩ := near
    apply Fourteen.cover
    rintro r low high ⟨y,side,bad⟩
    change w < r+4*j.s.high at low
    change r ≤ w+3*j.s.high at high
    have close : |y-Nineteen.place j.s e.y k| ≤ 6*(j.s.B:ℤ) := by
      rw [Ten.in_I] at side
      simp only [ite_true,show j.M.B=j.s.B from rfl] at side
      rw [abs_le] at near ⊢
      omega
    have back : e.u < r+attribSpan j.s := by
      refine lt_of_lt_of_le ?_ (add_le_add_right (long_history q.core.size) r)
      rw [← eq,show r+900000000004*j.s.high = (r+4*j.s.high)+900000000000*j.s.high by ring]
      exact add_lt_add_left (date.1.trans_lt low) _
    have late : r ≤ X+3*j.s.high := high.trans (add_le_add_left date.2 _)
    have span : (210:ℤ)*j.s.B ≤ (j.s.next.B:ℤ) := by
      rw [(limits j.s).1]
      exact_mod_cast Nat.mul_le_mul_right j.s.B (stages j.s).1
    have seen : hitAt j.s j.L j.h e.y e.a false y r :=
      ⟨test_interior on (by omega),
        ⟨e.past f r back,late.trans ((add_le_add_left Xv _).trans e.stop)⟩,bad⟩
    exact (c.first r ⟨no_old_hit q.first q.hit seen,y,seen⟩).not_ge late
  have row (w) (hw : w ∈ Set.Icc z X) : rowOn j.r j.h e.y w := by
    rcases le_total w e.u with h|h
    · exact q.first.row w h (by
        rw [settle_full j.s wide]; exact eq.ge.trans (add_le_add_left hw.1 _))
    exact (q.solid f c (z:=w) (h.trans le_self_add) hw.2).row w ⟨le_rfl,hw.2⟩
  have on' : t ∈ Set.Icc z X := ⟨le_self_add.trans room.le,stop⟩
  exact j.thawed_rim (a:=z) (b:=X)
    (fun x near w lo hi => test x near w ⟨le_self_add.trans lo.le,hi⟩)
    (fun k on w hw => test _ (j.rim_self on) w hw)
    (fun w hw => (row w hw).cohort) room stop (j.rim_self on) (j.cohort_resident (row t on').cohort on)

/-- The end cell of the row, seen from its address. -/
theorem end_seat {x : ℤ} {n : ℕ} (c : Bool) (on : n < j.s.Q) (seat : (plate j x t n).addr.val = (n:ℤ))
    (at' : n = if c then j.s.Q-1 else 0) : endCell c (atCell j.A ⟨baseAt j.A x n,t⟩).toHead := by
  change (plate j x t n).addr.val % (j.s.Q:ℤ) = _
  rw [seat,Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast on),at']
  cases c <;> simp only [endAddr,Bool.false_eq_true,ite_false,ite_true]
  · rfl
  change ((j.s.Q-1:ℕ):ℤ) = (j.s.Q:ℤ)-1
  omega

/-- `Urgent.frame` with three pitches of margin in place of 130. -/
theorem Urgent.shore_frame (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (wide : r.L+1 ≤ r.R) (l : 3 ≤ r.L) (h : r.R+3 ≤ j.s.Q) (size : 900000000000 ≤ j.s.Q)
    (c : Calendar e v b X) (last : T ≤ v+60000000*j.s.high) (seen : e.planted r a T)
    (long : X+23*j.s.high ≤ T) :
    Frame j e.y (r.L-2) (r.R+1) (X-2*j.s.high) X (X+23*j.s.high) T := by
  have H := high_pos j
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have old := c.old
  have two : 2*j.s.high ≤ X :=
    (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have xT : X ≤ T := le_self_add.trans long
  have order : X-2*j.s.high ≤ T := tsub_le_self.trans xT
  have ev : T ≤ e.v := last.trans q.room.le
  have rows (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) := q.old_row f c (back ht.1) ht.2
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) T) :
      Kept e n t := q.kept f cover c last seen ⟨on,out⟩ (back ht.1) ht.2
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) T) : joint j.A e.y t n :=
    q.kept_joint f cover c last seen on out (back ht.1) ht.2
  have run (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) T :=
    ⟨j.ground,order,fun t ht => (kept n on out t ht).live,fun t ht => (kept n on out t ht).test⟩
  have rim (m) (hm : onRim (r.L-2) (r.R+1) m) : m < j.s.Q ∧ (m < r.L ∨ r.R ≤ m) := by
    unfold onRim at hm
    omega
  have date {t : Time} (ht : X-2*j.s.high ≤ t) : e.u ≤ t+6*j.s.high := by
    refine c.seen.trans ((add_le_add_left (back ht) _).trans ?_)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by rw [←NNReal.coe_le_coe]; norm_num) zero_le) _
  have cold (n) (on : n < j.s.Q) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) :
      (plate j e.y t n).frozen.val = 0 := q.row_cold f c size on (date ht.1) ht.2
  refine ⟨by omega,by omega,by omega,by omega,eq.le,le_self_add,le_rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht m lo hi
    have on : m < j.s.Q := by omega
    exact ⟨((rows t ht).1.2.2 m on).2,placed_of_members (rows t ht).1 on,
      cold m (by omega) t ht⟩
  · intro t ht m lo hi
    have on : m+1 < j.s.Q := by omega
    exact (rows t ht).1.1.1.2 m on
  · intro m lo hi t ht
    exact q.late_test f c (by omega) ht.1 (ht.2.trans ev)
  · exact fun m hm => run m (rim m hm).1 (rim m hm).2
  · exact fun m hm t ht => (kept m (rim m hm).1 (rim m hm).2 t ht).seat
  · exact fun t ht => tied _ (by omega) (by omega) t ht
  · exact fun t ht => tied _ (by omega) (by omega) t ht
  · exact fun m hm t ht => (kept m (rim m hm).1 (rim m hm).2 t ht).top
  · intro t ht pay pt
    refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (r.L-2-n)) (N:=r.L-2) (dir:=false)
      ?_ eq.le ?_ ?_ ?_ ?_ (r.L-2) 0 (by omega) t ht pay pt
    · intro n hn
      have := (j.pitch_next e.y (r.L-2-(n+1))).2
      rw [show r.L-2-(n+1)+1 = r.L-2-n by omega] at this
      exact this
    · exact fun n hn => run _ (by omega) (by omega)
    · intro n hn t ht
      have := tied (r.L-2-(n+1)) (by omega) (by omega) t ht
      unfold joint at this
      rw [show r.L-2-(n+1)+1 = r.L-2-n by omega] at this
      exact Thirteen.swap _ _ _ this
    · intro t ht
      exact end_seat false (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp)
    · exact fun n hn t ht _ => cold _ (by omega) t ht
  · intro t ht pay pt
    refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (r.R+1+n)) (N:=j.s.Q-2-r.R) (dir:=true)
      ?_ eq.le ?_ ?_ ?_ ?_ (j.s.Q-2-r.R) 0 (by omega) t ht pay pt
    · exact fun n hn => (j.pitch_next e.y (r.R+1+n)).1
    · exact fun n hn => run _ (by omega) (by omega)
    · exact fun n hn t ht => tied (r.R+1+n) (by omega) (by omega) t ht
    · intro t ht
      exact end_seat true (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp; omega)
    · exact fun n hn t ht _ => cold _ (by omega) t ht

/-- A lip at age zero is never corrected backwards. -/
theorem Urgent.shore_age (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (wide : r.L+1 ≤ r.R) (l : 3 ≤ r.L) (h : r.R+3 ≤ j.s.Q) (size : 900000000000 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    {dir : Bool} (at' : if dir then k+1 = r.L else k = r.R) (au : a ≤ u) (last : u ≤ v+60000000*j.s.high)
    (seen : e.planted r a u)
    (zero : (spot j (baseAt j.A e.y k) u).age.on = 0)
    (sync : Seventeen.moves (Control.pulseRead (j.inputAt (baseAt j.A e.y k) u))
      (j.data (baseAt j.A e.y k) u).depth)
    (paid : Control.permitted (j.inputAt (baseAt j.A e.y k) u)) :
    (j.data (baseAt j.A e.y k) u).raise = true := by
  by_contra down
  replace down : (j.data (baseAt j.A e.y k) u).raise = false := Bool.eq_false_iff.mpr down
  obtain ⟨X,c⟩ := q.calendar late
  have H := high_pos j
  have width := r.middle (by omega) (by omega)
  unfold delta at width
  have kin : k < j.s.Q ∧ (k < r.L ∨ r.R ≤ k) := by
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at at' <;> omega
  obtain ⟨on,ext⟩ := kin
  have two : 2*j.s.high ≤ X := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans c.old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have date {t : Time} (ht : X-2*j.s.high ≤ t) : e.u ≤ t+6*j.s.high := by
    refine c.seen.trans ((add_le_add_left (back ht) _).trans ?_)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by rw [←NNReal.coe_le_coe]; norm_num) zero_le) _
  obtain ⟨g,pg,_,_,both,_,rear,front,_⟩ := sync
  have pg : points (spot j (baseAt j.A e.y k) u).frozen g := pg
  have marked := marked_of pg
  have Xu : X < u := by
    by_contra! no
    refine marked (q.row_cold f c size on ?_ no)
    refine q.land.starts.trans (q.land.near.ge.trans ((add_le_add_left au _).trans ?_))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) u) :
      Kept e n t := q.kept f cover c last seen ⟨on,out⟩ (back ht.1) ht.2
  have order : X-2*j.s.high ≤ u := tsub_le_self.trans Xu.le
  have run (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) u :=
    ⟨j.ground,order,fun t ht => (kept n on out t ht).live,fun t ht => (kept n on out t ht).test⟩
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) u) : joint j.A e.y t n :=
    q.kept_joint f cover c last seen on out (back ht.1) ht.2
  have cold (n) (on : n < j.s.Q) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) :
      (plate j e.y t n).frozen.val = 0 := q.row_cold f c size on (date ht.1) ht.2
  have here : (j.data (baseAt j.A e.y k) u).kind = .member := (run k on ext).live u ⟨order,le_rfl⟩
  have full : (j.data (baseAt j.A e.y k) u).syncWait.val = 128 := LipCount.permitted_full here paid
  have room : X+83*j.M.P.upper ≤ u := by
    have hX : X ∈ Set.Icc (X-2*j.s.high) u := ⟨tsub_le_self,Xu.le⟩
    have zero := cold_sync ((run k on ext).until hX.1 hX.2) eq.le
      (cold k on X ⟨tsub_le_self,le_rfl⟩)
    obtain ⟨n,cost,low⟩ := meter_paid (Side.sub k (run k on ext) hX.1 Xu.le le_rfl) zero
    have big : (128:Time) ≤ n := by exact_mod_cast full.symm.trans_le low
    have h : 2*j.M.P.upper ≤ 3*j.M.P.lower := (limits j.s).2.2.2.2
    have q := mul_le_mul_of_nonneg_right big (zero_le : 0 ≤ j.M.P.lower)
    rw [←NNReal.coe_le_coe] at h q cost ⊢
    push_cast at h q cost ⊢
    linarith [j.M.P.upper.coe_nonneg]
  have long : X+23*j.s.high ≤ u :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) X).trans room
  have space : X+23*j.s.high+60*j.M.P.upper ≤ u := by
    refine le_trans (le_of_eq ?_) room
    change X+23*j.M.P.upper+60*j.M.P.upper = _
    ring
  have F := q.shore_frame f cover wide l h size c last seen long
  have hu : u ∈ Set.Icc (X-2*j.s.high) u := ⟨order,le_rfl⟩
  have near := rim_bound f F u ⟨Xu.le,le_rfl⟩
  have big := Frame.big f
  have home : g = dir := by
    by_contra ne
    have ge : g = !dir := by cases g <;> cases dir <;> simp_all
    rw [ge] at pg
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at at'
      refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (k+n)) (N:=j.s.Q-1-k) (dir:=true) (X:=X)
        ?_ eq.le ?_ ?_ ?_ ?_ (j.s.Q-1-k) 0 (by omega)
        u hu (by change 0 < (j.data (baseAt j.A e.y k) u).syncWait.val; omega) pg
      · exact fun n hn => (j.pitch_next e.y (k+n)).1
      · exact fun n hn => run _ (by omega) (by omega)
      · exact fun n hn t ht => tied (k+n) (by omega) (by omega) t ht
      · intro t ht
        exact end_seat true (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp; omega)
      · exact fun n hn t ht _ => cold _ (by omega) t ht
    simp only [ite_true] at at'
    refine paid_shore (j:=j) (c:=fun n => baseAt j.A e.y (k-n)) (N:=k) (dir:=false) (X:=X)
      ?_ eq.le ?_ ?_ ?_ ?_ k 0 (by omega)
      u hu (by change 0 < (j.data (baseAt j.A e.y k) u).syncWait.val; omega) pg
    · intro n hn
      have := (j.pitch_next e.y (k-(n+1))).2
      rw [show k-(n+1)+1 = k-n by omega] at this
      exact this
    · exact fun n hn => run _ (by omega) (by omega)
    · intro n hn t ht
      have := tied (k-(n+1)) (by omega) (by omega) t ht
      unfold joint at this
      rw [show k-(n+1)+1 = k-n by omega] at this
      exact Thirteen.swap _ _ _ this
    · intro t ht
      exact end_seat false (by omega) (kept _ (by omega) (by omega) t ht).seat (by simp)
    · exact fun n hn t ht _ => cold _ (by omega) t ht
  subst home
  have look (s) : (Control.pulseRead (j.inputAt (baseAt j.A e.y k) u)).side s =
      ⟨spot j (Gap15.near j.A (baseAt j.A e.y k) s) u,
        (j.data (Gap15.near j.A (baseAt j.A e.y k) s) u).raise⟩ := by
    have site := side_at (j:=j) (x:=baseAt j.A e.y k) (u:=u) (r:=s) (both s).1
    change (⟨((j.inputAt (baseAt j.A e.y k) u).side s).2.repair.toCell,
      ((j.inputAt (baseAt j.A e.y k) u).side s).2.raise⟩ : Marked j.s) = _
    rw [site]; rfl
  have fit := (both g).2
  rw [look g] at fit front
  rw [look (!g)] at rear
  change jump (j.data (baseAt j.A e.y k) u).raise _ _ = 1 at rear
  change 0 < jump (j.data (baseAt j.A e.y k) u).raise _ _ at front
  rw [down] at rear front
  obtain ⟨n,hn⟩ : ∃ n, r.R+1 = r.L-2+n := ⟨r.R+1-(r.L-2),by omega⟩
  rw [hn] at F near
  have young (m) (hm : onRim (r.L-2) (r.L-2+n) m) : (plate j e.y u m).age.on < j.s.U-1 := by
    have := F.top m hm u hu; omega
  have rl : onRim (r.L-2) (r.L-2+n) (r.L-2) := .inl rfl
  have rr : onRim (r.L-2) (r.L-2+n) (r.L-2+n) := .inr (.inr (.inr rfl))
  cases g
  · simp only [Bool.false_eq_true,ite_false] at at'
    obtain rfl : k = r.L-2+n-1 := by omega
    have L := F.lane_right
    have n1 := L.next 1 (by have := L.long; omega)
    have n0 := L.back 0 (by have := L.long; omega)
    simp only [zero_add] at n0
    simp only [Bool.not_false] at rear n0
    rw [n1] at fit front
    rw [n0] at rear
    refine L.lip_rises big space zero paid.1 pg down fit front rear (young _ (by simpa using rr)) ?_ ?_
    · simp only [Nat.sub_zero,show r.L-2+n-n = r.L-2 by omega]
      rw [abs_sub_comm]
      refine near.trans (by push_cast; omega)
    · intro t at_ tT ago
      simp only [show r.L-2+n-n = r.L-2 by omega]
      exact F.drift rl at_ tT le_rfl ago
  simp only [ite_true] at at'
  obtain rfl : k = r.L-2+1 := by omega
  have L := F.lane_left
  have n1 := L.next 1 (by have := L.long; omega)
  have n0 := L.back 0 (by have := L.long; omega)
  simp only [zero_add] at n0
  rw [n1] at fit front
  rw [n0] at rear
  refine L.lip_rises big space zero paid.1 pg down fit front rear (young _ rl) ?_ ?_
  · refine near.trans (by push_cast; omega)
  · exact fun t at_ tT ago => F.drift rr at_ tT le_rfl ago

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.shore_age
