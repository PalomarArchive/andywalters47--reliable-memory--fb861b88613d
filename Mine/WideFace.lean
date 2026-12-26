module

public import Mine.WideAge
public import Finish.RowOn
public import Finish.On.ShoulderLife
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

/-! The first test at the two faces holds outright: a lip at age zero is only ever corrected forwards. -/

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

/-- Between the landing and the first hit no pitch well inside the row is marked for a correction. -/
theorem Urgent.unpinned (q : e.Urgent i v a b) (f : funded j.s) (c : Calendar e v b X)
    (date : a ≤ t) (stop : t ≤ X) (on : Stage.inside j.s k Twelve.reach) :
    (stateRow j.r j.h e.y t k).frozen.val = 0 := by
  have H := high_pos j
  let z := e.u-calendarWait*j.s.high
  have zu : e.u ≤ z+calendarWait*j.s.high := le_tsub_add
  have near := q.land.near
  have st := q.land.starts
  have ro := q.land.room
  have bf := c.before
  have old := c.old
  have paid : z+2814*j.s.high ≤ t := by
    rcases le_total (calendarWait*j.s.high) e.u with h|h
    · have eq : z+calendarWait*j.s.high = e.u := tsub_add_cancel_of_le h
      have eq := congrArg NNReal.toReal eq
      have near := congrArg NNReal.toReal near
      unfold calendarWait at eq
      rw [←NNReal.coe_le_coe] at *; rw [←NNReal.coe_lt_coe] at H; push_cast at *; linarith
    have eq : z = 0 := tsub_eq_zero_of_le h
    rw [eq]
    have near := congrArg NNReal.toReal near
    rw [←NNReal.coe_lt_coe] at H bf
    rw [←NNReal.coe_le_coe] at *; push_cast at *; linarith
  have zt : z ≤ t := le_self_add.trans paid
  have s := q.solid f c zu (zt.trans stop)
  have s' : j.SolidOn e.y z t := ⟨zt,fun k on w hw => s.guard k on w ⟨hw.1,hw.2.trans stop⟩,
    fun w hw => s.row w ⟨hw.1,hw.2.trans stop⟩⟩
  exact s'.thawed on ((pin_paid z).trans paid)

/-- A lip at age zero is never corrected backwards. -/
theorem Urgent.face_age (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (wide : r.L+1 ≤ r.R) (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    {dir : Bool} (edge : mouth (j:=j) r k dir) (au : a ≤ u) (last : u ≤ v+60000000*j.s.high)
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
  have at' := edge.2.2
  have kin : k < j.s.Q ∧ (k < r.L ∨ r.R ≤ k) ∧ 129 ≤ k ∧ k+130 ≤ j.s.Q := by
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at at' <;> omega
  obtain ⟨on,ext,k0,k1⟩ := kin
  have two : 2*j.s.high ≤ X := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans c.old
  have eq : X-2*j.s.high+2*j.s.high = X := tsub_add_cancel_of_le two
  have back {t : Time} (ht : X-2*j.s.high ≤ t) : X ≤ t+2*j.s.high := eq.ge.trans (add_le_add_left ht _)
  have inn (n) (lo : 64 ≤ n) (hi : n+65 ≤ j.s.Q) : Stage.inside j.s n Twelve.reach := by
    unfold Stage.inside Twelve.reach delta; omega
  obtain ⟨g,pg,_,_,both,_,rear,front,_⟩ := sync
  have pg : points (spot j (baseAt j.A e.y k) u).frozen g := pg
  have marked := marked_of pg
  have Xu : X < u := by
    by_contra! no
    exact marked (q.unpinned f c au no (inn k (by omega) (by omega)))
  have kept (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) u) :
      Kept e n t := q.kept f cover c last seen ⟨on,out⟩ (back ht.1) ht.2
  have order : X-2*j.s.high ≤ u := tsub_le_self.trans Xu.le
  have run (n) (on : n < j.s.Q) (out : n < r.L ∨ r.R ≤ n) :
      MemberRun j.A (baseAt j.A e.y n) (X-2*j.s.high) u :=
    ⟨j.ground,order,fun t ht => (kept n on out t ht).live,fun t ht => (kept n on out t ht).test⟩
  have tied (n) (on : n+1 < j.s.Q) (out : n+1 < r.L ∨ r.R ≤ n) (t)
      (ht : t ∈ Set.Icc (X-2*j.s.high) u) : joint j.A e.y t n :=
    q.kept_joint f cover c last seen on out (back ht.1) ht.2
  have cold (n) (lo : 64 ≤ n) (hi : n+65 ≤ j.s.Q) (t) (ht : t ∈ Set.Icc (X-2*j.s.high) X) :
      (plate j e.y t n).frozen.val = 0 :=
    (q.old_row f c (back ht.1) ht.2).2 n (inn n lo hi)
  have here : (j.data (baseAt j.A e.y k) u).kind = .member := (run k on ext).live u ⟨order,le_rfl⟩
  have full : (j.data (baseAt j.A e.y k) u).syncWait.val = 128 := LipCount.permitted_full here paid
  have room : X+83*j.M.P.upper ≤ u := by
    have hX : X ∈ Set.Icc (X-2*j.s.high) u := ⟨tsub_le_self,Xu.le⟩
    have zero := cold_sync ((run k on ext).until hX.1 hX.2) eq.le
      (cold k (by omega) (by omega) X ⟨tsub_le_self,le_rfl⟩)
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
  have F := q.frame f cover wide l h c last seen long
  have hu : u ∈ Set.Icc (X-2*j.s.high) u := ⟨order,le_rfl⟩
  have near := rim_bound f F u ⟨Xu.le,le_rfl⟩
  have big := Frame.big f
  have top (z : ℤ) (t) : Fourteen.height (atCell j.A ⟨z,t⟩).frozen ≤ 63 := by
    have := Set.mem_Icc.mp (atCell j.A ⟨z,t⟩).frozen.property
    unfold Twelve.reach delta at this
    unfold Fourteen.height
    omega
  have home : g = dir := by
    by_contra ne
    have ge : g = !dir := by cases g <;> cases dir <;> simp_all
    rw [ge] at pg
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at at'
      refine paid_home (j:=j) (c:=fun n => baseAt j.A e.y (k+n)) (N:=63) (dir:=true) (X:=X)
        ?_ eq.le ?_ ?_ ?_ _ 0 (by have := top (baseAt j.A e.y k) u; exact (Nat.zero_add _).trans_le this)
        u hu (by change 0 < (j.data (baseAt j.A e.y k) u).syncWait.val; omega) pg rfl
      · exact fun n hn => (j.pitch_next e.y (k+n)).1
      · exact fun n hn => run _ (by omega) (by omega)
      · exact fun n hn t ht => tied (k+n) (by omega) (by omega) t ht
      · exact fun n hn t ht _ => cold _ (by omega) (by omega) t ht
    simp only [ite_true] at at'
    refine paid_home (j:=j) (c:=fun n => baseAt j.A e.y (k-n)) (N:=63) (dir:=false) (X:=X)
      ?_ eq.le ?_ ?_ ?_ _ 0 (by have := top (baseAt j.A e.y k) u; exact (Nat.zero_add _).trans_le this)
      u hu (by change 0 < (j.data (baseAt j.A e.y k) u).syncWait.val; omega) pg rfl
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
    · exact fun n hn t ht _ => cold _ (by omega) (by omega) t ht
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

/-- The first of the two face tests of `safeMouth`, alone and without hypotheses on the damage. -/
theorem Urgent.zero_test (q : e.Urgent i v a b) (f : funded j.s) (cover : e.contained r)
    (gap : r.L+1 ≤ r.R) (l : 130 ≤ r.L) (h : r.R+130 ≤ j.s.Q) (late : 300000000002*j.s.high < b)
    (short : T ≤ v+60000000*j.s.high) :
    ∀ k dir, mouth (j:=j) r k dir → ∀ u w, b < w → w ≤ T →
      PhysicalRead j.A (Nineteen.place j.s e.y k) u w → e.planted r a u →
      let z := j.readControl (Nineteen.place j.s e.y k) u
      (Control.cells z).center.age.on = 0 →
        Seventeen.moves (Control.pulseRead z) z.center.2.depth →
        Control.permitted z → z.center.2.raise = true := by
  intro k dir edge u w bw wT act seen z start sync paid
  have au : a ≤ u := by
    have h : a+j.s.high < u+j.s.high := by
      refine lt_of_le_of_lt ?_ (bw.trans act.short)
      rw [←q.land.near,two_mul]
      exact add_le_add_right le_self_add _
    exact (lt_of_add_lt_add_right h).le
  exact q.face_age f cover gap l h late edge au ((act.before.le.trans wT).trans short) seen start sync paid
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
#print axioms Gacs.Paper.Frontier.Stage.RecoveryWindow.Urgent.zero_test
