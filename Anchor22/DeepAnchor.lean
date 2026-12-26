module

public import Cut22.Result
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

@[expose] public section

namespace Gacs.Paper.Frontier.Stage.RecoveryWindow
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen NearTurn
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {i k m n : ℕ} {a b s t u v : Time}
  {e : j.RecoveryWindow} {c : Bool}

open Chain LipCount
variable {k : ℕ} {X T : Time} {r : Rims j.s}

theorem Urgent.anchor_joint (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (on : k+1 < j.s.Q) (outside : k+1 < r.L ∨ r.R ≤ k)
    (date : t ∈ Set.Icc a e.v) (seen : e.heldFlanks r a t) :
    joint j.A e.y t k := by
  have l : flank (j:=j) r k := ⟨by omega,by omega⟩
  have h : flank (j:=j) r (k+1) := ⟨on,by omega⟩
  have main := q.flank_run cover l date seen
  have peer := q.flank_run cover h date seen
  rw [← (j.pitch_next e.y k).1] at peer
  have ne : ¬endCell true (j.occupant (Nineteen.place j.s e.y k) t).toHead := by
    change ¬index (j.markAt (Nineteen.place j.s e.y k) t).toHead = (j.s.Q:ℤ)-1
    rw [index,q.still_at f l.1 main,Int.emod_eq_of_lt (by omega)
      (by change (k:ℤ) < j.s.Q; omega)]
    omega
  have jnt := q.bond f l.1 main peer ne
  unfold Gap15.neighborsAt at jnt
  rw [(j.pitch_next e.y k).1] at jnt
  exact jnt

set_option maxHeartbeats 1900000 in
theorem Urgent.no_paid_deep (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (size : 900000000000 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    (nonempty : r.L < r.R) (buf : ∀ n, n ≤ k+63 → k ≤ n+63 → flank (j:=j) r n)
    (edge : 63 ≤ k) (au : a ≤ u) (last : u ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a u)
    (_zero : (spot j (baseAt j.A e.y k) u).age.on = 0)
    (sync : Seventeen.moves (Control.pulseRead (j.inputAt (baseAt j.A e.y k) u))
      (j.data (baseAt j.A e.y k) u).depth)
    (paid : Control.permitted (j.inputAt (baseAt j.A e.y k) u)) :
    (j.data (baseAt j.A e.y k) u).raise = true := by
  exfalso
  obtain ⟨X,c⟩ := q.calendar late
  have two : 2*j.s.high ≤ X := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans c.old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have date {t : Time} (ht : X-2*j.s.high ≤ t) : e.u ≤ t+6*j.s.high := by
    refine c.seen.trans ((add_le_add_left (back ht) _).trans ?_)
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (by rw [←NNReal.coe_le_coe]; norm_num) zero_le) _
  obtain ⟨g,pg,_⟩ := sync
  have pg : points (spot j (baseAt j.A e.y k) u).frozen g := pg
  have marked := marked_of pg
  have Xu : X < u := by
    by_contra! no
    refine marked (q.row_cold f c size (buf k (by omega) (by omega)).1 ?_ no)
    refine q.land.starts.trans (q.land.near.ge.trans ((add_le_add_left au _).trans ?_))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have order : X-2*j.s.high ≤ u := tsub_le_self.trans Xu.le
  have run (n) (fl : flank (j:=j) r n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) u := by
    have facts (t) (ht : t ∈ Set.Icc (X-2*j.s.high) u) :
        member j.A (baseAt j.A e.y n) t ∧ guard j.M j.h (baseAt j.A e.y n) t true := by
      rcases le_or_gt a t with yes|early
      · exact ⟨seen n fl _ ⟨yes,ht.2⟩,
          q.tested fl.1 (cover n fl.1 fl.2) yes (ht.2.trans (last.trans q.room.le))⟩
      have old := q.verge_kept_at f cover c (ht.2.trans last)
        (fun _ _ _ h => False.elim (early.not_ge (h.1.trans h.2))) fl (back ht.1) le_rfl
      exact ⟨old.live,old.test⟩
    exact ⟨j.ground,order,fun m tm => (facts m tm).1,fun m tm => (facts m tm).2⟩
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) u) : joint j.A e.y t n := by
    rcases le_or_gt a t with yes|early
    · exact q.anchor_joint f cover on out ⟨yes,ht.2.trans (last.trans q.room.le)⟩
        (fun m fl w h => seen m fl w ⟨h.1,h.2.trans ht.2⟩)
    exact q.verge_kept_at_joint f cover c (ht.2.trans last)
      (fun _ _ _ h => False.elim (early.not_ge (h.1.trans h.2))) on out (back ht.1) le_rfl
  have cold (n) (on : n < j.s.Q) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) :
      (plate j e.y t n).frozen.val = 0 := q.row_cold f c size on (date ht.1) ht.2
  have hu : u ∈ Set.Icc (X-2*j.s.high) u := ⟨order,le_rfl⟩
  have here : (j.data (baseAt j.A e.y k) u).kind = .member := (run k (buf k (by omega) (by omega))).live u hu
  have full : 0 < (j.data (baseAt j.A e.y k) u).syncWait.val := by
    have enough : (j.data (baseAt j.A e.y k) u).syncWait.val = 128 := LipCount.permitted_full here paid
    omega
  let h := Fourteen.height (spot j (baseAt j.A e.y k) u).frozen
  have cap : 0+h ≤ 63 := by
    have H := (spot j (baseAt j.A e.y k) u).frozen.property
    change -(63:ℤ) ≤ _ ∧ _ ≤ (63:ℤ) at H
    unfold h Fourteen.height
    omega
  cases g
  · refine paid_home (j:=j) (c:=fun n => baseAt j.A e.y (k-n)) (N:=63) (dir:=false) (X:=X)
      ?_ eq.le ?_ ?_ ?_ h 0 cap u hu full pg rfl
    · intro n hn
      have := (j.pitch_next e.y (k-(n+1))).2
      rw [show k-(n+1)+1 = k-n by omega] at this
      exact this
    · exact fun n hn => run _ (buf _ (by omega) (by omega))
    · intro n hn t ht
      have x := buf (k-n) (by omega) (by omega)
      have y := buf (k-(n+1)) (by omega) (by omega)
      unfold flank at x y
      have h' := tied (k-(n+1)) (by omega) (by omega) t ht
      unfold joint at h'
      rw [show k-(n+1)+1 = k-n by omega] at h'
      exact Thirteen.swap _ _ _ h'
    exact fun n hn t ht _ => cold _ (buf _ (by omega) (by omega)).1 t ht
  refine paid_home (j:=j) (c:=fun n => baseAt j.A e.y (k+n)) (N:=63) (dir:=true) (X:=X)
    ?_ eq.le ?_ ?_ ?_ h 0 cap u hu full pg rfl
  · exact fun n _ => (j.pitch_next e.y (k+n)).1
  · exact fun n hn => run _ (buf _ (by omega) (by omega))
  · intro n hn t ht
    have x := buf (k+n) (by omega) (by omega)
    have y := buf (k+n+1) (by omega) (by omega)
    unfold flank at x y
    exact tied _ (by omega) (by omega) t ht
  exact fun n hn t ht _ => cold _ (buf _ (by omega) (by omega)).1 t ht

set_option maxHeartbeats 1300000 in
theorem Urgent.deep_age (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (nonempty : r.L < r.R) (buf : ∀ n, n ≤ k+63 → k ≤ n+63 → flank (j:=j) r n)
    (edge : 63 ≤ k) (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : e.heldFlanks r a t) :
    (stateRow j.r j.h e.y t k).age.on + 4*j.s.Q < j.s.U := by
  have ext := buf k (by omega) (by omega)
  have on := ext.1
  have all := q.flank_run cover ext date seen
  rcases le_total t b with pre|late
  · have age := q.initial_age ⟨all.first,pre⟩ on
    omega
  let y := Nineteen.place j.s e.y k
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have run : MemberRun j.A y b t :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have span : t ≤ b+60000020*j.s.high := by
    have h := short.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
    exact h
  have ticks := full_grid g run (limits j.s).2.2.2.2 span
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age.on
  have up (i : ℕ) (l : i ≤ g.n) : age i ≤ age 0+i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have h : age (i+1) ≤ age i+1 := by
        by_cases change : j.h y (g.date (i+1)) = j.h y (g.date i)
        · simp only [age,change]
          omega
        obtain ⟨w,called,eq⟩ := PairGrid.active (A:=j.A) g run l change
        have came := run.live _ ⟨(g.point (Nat.le_of_succ_le l)).1,(g.point (Nat.le_of_succ_le l)).2.1⟩
        unfold member at came
        rw [←eq] at came
        have aw : a ≤ w := by
          have z : a+j.s.high ≤ b := by
            have ds := q.land.near
            rw [two_mul] at ds
            exact (add_le_add_right le_self_add _).trans ds.le
          exact (lt_of_add_lt_add_right ((z.trans (g.point l).1).trans_lt called.short)).le
        have wt := called.before.le.trans (g.point l).2.1
        have aim := q.no_paid_deep f cover (Stage.settled_width j big) (q.late_start f init big)
          nonempty buf edge aw (wt.trans short) (fun n g u hu => seen n g u ⟨hu.1,hu.2.trans wt⟩)
        have move := forward_price (j:=j) (j.physical (atTime j.h w) y _ called.called)
          came (run.live _ ⟨(g.point l).1,(g.point l).2.1⟩) aim
        change age (i+1) ≤ (j.A.F (j.A.h y w)).age.on+1 at move
        rw [eq] at move
        exact move
      omega
  have end' := up g.n le_rfl
  simp only [age,g.first,g.last] at end'
  change (stateRow j.r j.h e.y t k).age.on ≤ (stateRow j.r j.h e.y b k).age.on+g.n at end'
  have start := q.initial_age ⟨ab,le_rfl⟩ on
  have := q.core.size
  omega

/-- In a late window the same pitch is never read near the start of the window either. -/
theorem Urgent.deep_low (q : e.Urgent i v a b) (cover : e.nearClear r) (ext : flank (j:=j) r k)
    (date : t ∈ Set.Icc a e.v) (short : t ≤ v+60000000*j.s.high) (seen : e.heldFlanks r a t) :
    Gacs.Paper.Frontier.Shift.back = 0 ∨ 1000 ≤ (stateRow j.r j.h e.y t k).age.on := by
  rcases q.deep with still|deep
  · exact .inl still
  right
  have size := q.core.size
  have first (w : Time) (h : w ∈ Set.Icc a b) : j.s.Q ≤ (stateRow j.r j.h e.y w k).age.on := by
    have stop := q.land.drySide.le.trans (le_self_add (a:=v) (b:=60000000*j.s.high))
    have low := deep w ⟨h.1,h.2.trans stop⟩
    have spread := pitch_distanceOn (n:=j.s.Q) (q.land.base _ h).1.2.1 ext.1 i
      (Nat.lt_of_succ_lt q.core.inner.2) (by have := ext.1; omega) (by have := q.core.inner.2; omega)
    omega
  rcases le_total t b with pre|late
  · have := first t ⟨date.1,pre⟩
    omega
  let y := Nineteen.place j.s e.y k
  have ab : a ≤ b := le_self_add.trans q.land.near.le
  have all := q.flank_run cover ext date seen
  have run : MemberRun j.A y b t :=
    ⟨j.ground,late,fun _ h => all.live _ ⟨ab.trans h.1,h.2⟩,
      fun _ h => all.tests _ ⟨ab.trans h.1,h.2⟩⟩
  obtain ⟨g⟩ := PairGrid.build j.ground.regular.finite y y run.first
  have span : t ≤ b+60000020*j.s.high := by
    have h := short.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+60000000=60000020 by norm_num] at h
    exact h
  have ticks := full_grid g run (limits j.s).2.2.2.2 span
  let age (i : ℕ) := (j.A.F (j.h y (g.date i))).age
  have start : (age 0).on = (stateRow j.r j.h e.y b k).age.on := by
    simp only [age,g.first]; rfl
  have top := q.initial_age ⟨ab,le_rfl⟩ ext.1
  have low := first b ⟨ab,le_rfl⟩
  have both (i : ℕ) (l : i ≤ g.n) : (age 0).on ≤ (age i).on+i ∧ (age i).on ≤ (age 0).on+i := by
    induction i with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ i ih =>
      have prev := ih (Nat.le_of_succ_le l)
      have m : |offset (age i) (age (i+1))| ≤ 1 := j.pin_step run g l
      have up : (age (i+1)).on ≤ (age i).on+1 ∨ ((age i).on = 0 ∧ (age (i+1)).on = j.s.U-1) := on_upper m
      have down : (age i).on ≤ (age (i+1)).on+1 ∨ ((age (i+1)).on = 0 ∧ (age i).on = j.s.U-1) := on_lower m
      omega
  have end' := (both g.n le_rfl).1
  have last : (age g.n).on = (stateRow j.r j.h e.y t k).age.on := by
    simp only [age,g.last]; rfl
  omega

end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
