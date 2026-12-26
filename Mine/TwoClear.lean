module

public import Mine.DepthTip
public import Mine.GapSeam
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

/- On a strip spanning at most 21 pitches, with two pitches left intact on each side,
the first visit to the last age would require a backwards move across zero.
Use the terminal-column version of the rim bound and the actual directed port.
Adapted from CLAUDE_1's ShoreFace and FRESH's DepthTip. -/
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

theorem Urgent.two_clear_age (q : e.Urgent i v a b) (f : funded j.s) (cover : e.nearClear r)
    (wide : r.L+1 ≤ r.R) (l : 2 ≤ r.L) (h : r.R+2 ≤ j.s.Q) (size : 900000000000 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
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
      Kept e n t := q.near_kept f cover c last seen ⟨on,out⟩ (back ht.1) ht.2
  have order : X-2*j.s.high ≤ u := tsub_le_self.trans Xu.le
  have run (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) u :=
    ⟨j.ground,order,fun t ht => (kept n on out t ht).live,fun t ht => (kept n on out t ht).test⟩
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) u) : joint j.A e.y t n :=
    q.near_kept_joint f cover c last seen on out (back ht.1) ht.2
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
  have F := q.near_frame f cover wide l h size c last seen long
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
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.two_clear_age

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
theorem two_retain_age (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (small : r.L+1 ≤ r.R ∧ 2 ≤ r.L ∧ r.R+2 ≤ j.s.Q) (ext : flank (j:=j) r k) (later : b < t)
    (stop : t ≤ e.v) (short : t ≤ v+60000000*j.s.high)
    (seen : ∀ n, flank (j:=j) r n → ∀ w ∈ Set.Ico a t, e.durable n w)
    (hold : ∀ w ∈ Set.Icc a t, member j.A (Nineteen.place j.s e.y k) w) : e.durable k t := by
  let y := Nineteen.place j.s e.y k
  have inside := cover _ ext.1 ext.2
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
  have age := q.near_age cover ext ⟨au,ut.le.trans stop⟩ (ut.le.trans short) past
  by_cases tip : lip (j:=j) r k
  case neg =>
    have ports := q.tip_near_ports f cover ext tip ⟨au,ut.le.trans stop⟩ past
    have step := j.whole_writeOn (j.physical (atTime j.h u) y _ read.called) mem ports
      (seen k ext u ⟨au,ut⟩).2
    have price : (j.A.F (j.A.h y w)).age.on ≤ (stateRow j.r j.h e.y u k).age.on+1 := step.2
    have := q.core.size
    exact bad ⟨step.1,by omega⟩
  have live := hold w ⟨ab.trans bw.le,wt⟩
  obtain ⟨dir,edge⟩ : ∃ dir : Bool, if dir then k+1 = r.L else k = r.R := by
    rcases tip.2 with yes|no
    · exact ⟨true,yes⟩
    exact ⟨false,no⟩
  have aim := q.two_clear_age f cover small.1 small.2.1 small.2.2 (Stage.settled_width j big)
    (q.late_start f init big) edge au (ut.le.trans short) past
  have price : (j.A.F (j.A.h y w)).age.on ≤ (stateRow j.r j.h e.y u k).age.on+1 :=
    forward_price (j:=j) (j.physical (atTime j.h u) y _ read.called) mem live aim
  have := q.core.size
  exact bad ⟨live, by omega⟩

/-- On an opening with two intact pitches on each side, membership buys the complete age conclusion on its whole interval. -/
theorem two_age_of_hold (q : e.Urgent i v a b) (f : funded j.s) (init : j.startBirth)
    (big : 400000000 ≤ p.plan.R) (cover : e.nearClear r)
    (small : r.L+1 ≤ r.R ∧ 2 ≤ r.L ∧ r.R+2 ≤ j.s.Q)
    {T : Time} (time : T ≤ v+60000000*j.s.high)
    (hold : ∀ k, flank (j:=j) r k → ∀ t ∈ Set.Icc a T, member j.A (Nineteen.place j.s e.y k) t) :
    e.planted r a T := by
  intro k side c date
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
  exact two_retain_age q f init big cover small pos later last short seen
    (fun u d => hold _ pos _ ⟨d.1,d.2.trans present⟩)
#print axioms two_age_of_hold
end GTargets
end
end Gacs.Paper.Frontier
