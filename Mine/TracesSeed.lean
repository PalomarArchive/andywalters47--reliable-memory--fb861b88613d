module

public import Mine.TracesThree
public import Mine.TracesRun
public import Mine.TracesLate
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

/-! Input 1 with forged mark timers allowed. A member left by the strike can carry a mark timer that is
about to run out, so a late loss may have no earlier loss behind it. Such a member has been open on one
side ever since. Two pitches of the band cannot both be open on the same side for 308 dwells, because
the pitches between them would be an island. So there are at most two such losses, one for each side, and
some three slots in a row before slot 18 have no loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i k l m n : ℕ} {a b s t u v w z T : Time}
  {side : Bool}

theorem Support.stepTo_back (k n : ℕ) :
    stepTo j.A (Seventeen.baseAt j.A x (k+n)) false n = Seventeen.baseAt j.A x k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stepTo,show k+(n+1) = k+n+1 by omega,prior_site]
    exact ih

namespace RecoveryWindow
variable {e : j.RecoveryWindow} {r : Rims j.s}

/-- The member at pitch k, there since s, is lost at w, and at no date in between was it linked on
this side. -/
structure SeedAt (j : Stage p d) (x : ℤ) (k : ℕ) (side : Bool) (s w : Time) : Prop where
  live : ∀ t ∈ Set.Ico s w, member j.A (Seventeen.baseAt j.A x k) t
  alone : ∀ t ∈ Set.Ico s w, ¬j.contact (Seventeen.baseAt j.A x k) side t
  gone : ¬member j.A (Seventeen.baseAt j.A x k) w

/-- A band member seen after the first purge carries the address of its pitch. -/
theorem Urgent.placed_at (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Lane r)
    (lk : r.L ≤ k) (kr : k < r.R) (start : v+5654*j.s.high ≤ t) (last : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) (live : member j.A (Seventeen.baseAt j.A e.y k) t) :
    (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val = (k:ℤ) := by
  have w := (q.fence f lane.l lane.h lane.cover).through last
  have border := q.protected_border f lane.l lane.h lane.cover last seen
  have loc : Seventeen.around j.A (e.opening r) 45 (Seventeen.baseAt j.A e.y k) := by
    refine ⟨_,in_opening lk kr,?_⟩
    rw [sub_self,abs_zero]
    positivity
  have eq := donor_column w border loc (by
    rw [show v+5654*j.s.high = v+22*j.s.high+5632*j.s.high by ring] at start
    exact start) le_rfl live
  have pos : (0:ℤ) < j.A.M.B := by exact_mod_cast j.A.M.width
  have same : (k:ℤ)*j.A.M.B = (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val*j.A.M.B := by
    have : e.y+(k:ℤ)*j.A.M.B =
      e.y+(j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val*j.A.M.B := eq
    omega
  exact (mul_right_cancel₀ pos.ne' same).symm

theorem Urgent.placed_inner (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Lane r)
    (lk : r.L ≤ k) (kr : k < r.R) (start : v+5654*j.s.high ≤ t) (last : t ≤ v+60000000*j.s.high)
    (seen : e.planted r a t) (live : member j.A (Seventeen.baseAt j.A e.y k) t) (dir : Bool) :
    ¬endCell dir (j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).toHead := by
  have addr := q.placed_at f lane lk kr start last seen live
  have := lane.l
  have := lane.h
  unfold endCell index
  change ¬((j.A.F (j.A.h (Seventeen.baseAt j.A e.y k) t)).addr.val % (j.s.Q:ℤ) = _)
  rw [addr,Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega)]
  cases dir
  · change ¬((k:ℤ) = 0)
    omega
  change ¬((k:ℤ) = (j.s.Q:ℤ)-1)
  omega

/-- For 308 dwells, two pitches of the band are not both members open on the same side. -/
theorem Urgent.one_open (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Lane r)
    (lk : r.L ≤ k) (kl : k < l) (lr : l < r.R)
    (start : v+51190*j.s.high ≤ s) (last : s+308*j.s.high ≤ v+60000000*j.s.high)
    (seen : e.planted r a (s+308*j.s.high))
    (one : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y k) t ∧
      ¬j.contact (Seventeen.baseAt j.A e.y k) side t)
    (two : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y l) t ∧
      ¬j.contact (Seventeen.baseAt j.A e.y l) side t) : False := by
  have width := r.middle (by have := lane.l; omega) (by have := lane.h; omega)
  unfold delta at width
  have top := lane.h
  have ps : purged j.A (v+45490*j.s.high) ≤ s := by
    refine le_trans (le_of_eq ?_) start
    change v+45490*j.s.high+5700*j.s.high = _
    ring
  have rows := span_rows (u:=v+45490*j.s.high) q.hit q.room le_self_add last
  have order : s ≤ s+308*j.s.high := le_self_add
  have view (m) (on : m < j.s.Q) (u) (lo : s+j.A.M.P.upper ≤ u) (hi : u ≤ s+308*j.s.high) :
      viewed j.A (Seventeen.baseAt j.A e.y m) u :=
    Support.inspect (rows m on) (ps.trans (le_self_add.trans lo)) hi
  have run (m) (on : m < j.s.Q)
      (live : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y m) t) :
      MemberRun j.A (Seventeen.baseAt j.A e.y m) s (s+308*j.s.high) :=
    ⟨j.ground,order,live,fun t ht => rows.checks _ on _ ⟨ps.trans ht.1,ht.2⟩⟩
  have mid : s+42*j.s.high ≤ s+308*j.s.high :=
    add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have early (t) (ht : s ≤ t) : v+5654*j.s.high ≤ t := by
    refine le_trans ?_ (start.trans ht)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have inner (m) (lm : r.L ≤ m) (mr : m < r.R) (dir : Bool)
      (live : ∀ t ∈ Set.Icc s (s+308*j.s.high), member j.A (Seventeen.baseAt j.A e.y m) t)
      (t) (lo : s ≤ t) (hi : t ≤ s+308*j.s.high) :
      ¬endCell dir (atCell j.A ⟨Seventeen.baseAt j.A e.y m,t⟩).toHead :=
    q.placed_inner f lane lm mr (early t lo) (hi.trans last)
      (fun n o z y => seen n o z ⟨y.1,y.2.trans hi⟩) (live t ⟨lo,hi⟩) dir
  obtain ⟨n,rfl⟩ : ∃ n, l = k+n+1 := ⟨l-k-1,by omega⟩
  cases side
  · refine lt_irrefl _ (island_recent (A:=j.A) (x:=Seventeen.baseAt j.A e.y k) (j:=true) (n:=n)
      (a:=s) (t:=s+308*j.s.high) (actualPurge j) j.ground (actualStrict j).watch
      (by unfold delta; omega)
      ((run k (by omega) (fun t h => (one t h).1)).during le_self_add mid le_rfl).run
      (fun m hm z lo hi => by
        rw [Support.stepTo_base]
        exact view (k+m) (by omega) z lo hi)
      (fun z lo hi => ?_) (fun z lo hi => (one z ⟨lo,hi⟩).2)
      (fun z lo hi => inner k lk (by omega) false (fun t h => (one t h).1) z lo hi)
      (fun z lo hi => (one z ⟨lo,hi⟩).1))
    rw [Support.stepTo_base]
    intro meet
    have back := opposite_contact.mpr (show j.contact (Seventeen.baseAt j.A e.y (k+n)) true z from meet)
    rw [forward_site] at back
    exact (two z ⟨lo,hi⟩).2 back
  refine lt_irrefl _ (island_recent (A:=j.A) (x:=Seventeen.baseAt j.A e.y (k+n+1)) (j:=false) (n:=n)
    (a:=s) (t:=s+308*j.s.high) (actualPurge j) j.ground (actualStrict j).watch
    (by unfold delta; omega)
    ((run (k+n+1) (by omega) (fun t h => (two t h).1)).during le_self_add mid le_rfl).run
    (fun m hm z lo hi => by
      rw [show k+n+1 = k+n+1-m+m by omega,Support.stepTo_back]
      exact view (k+n+1-m) (by omega) z lo hi)
    (fun z lo hi => ?_) (fun z lo hi => (two z ⟨lo,hi⟩).2)
    (fun z lo hi => inner (k+n+1) (by omega) lr true (fun t h => (two t h).1) z lo hi)
    (fun z lo hi => (two z ⟨lo,hi⟩).1))
  rw [show k+n+1 = k+1+n by omega,Support.stepTo_back]
  intro meet
  have back := opposite_contact.mpr (show j.contact (Seventeen.baseAt j.A e.y (k+1)) false z from meet)
  rw [prior_site] at back
  exact (one z ⟨lo,hi⟩).2 back

/-- All losses of this kind on one side are the same loss. -/
theorem Urgent.one_seed (q : e.Urgent i v a b) (f : funded j.s) (lane : e.Lane r)
    (start : v+51190*j.s.high ≤ s) (last : s+308*j.s.high ≤ v+60000000*j.s.high)
    (seen : e.planted r a (s+308*j.s.high))
    (lk : r.L ≤ k) (kr : k < r.R) (ll : r.L ≤ l) (lr : l < r.R)
    (sw : s+308*j.s.high < w) (sz : s+308*j.s.high < z)
    (one : SeedAt j e.y k side s w) (two : SeedAt j e.y l side s z) : w = z := by
  have at₁ (t) (h : t ∈ Set.Icc s (s+308*j.s.high)) : t ∈ Set.Ico s w := ⟨h.1,h.2.trans_lt sw⟩
  have at₂ (t) (h : t ∈ Set.Icc s (s+308*j.s.high)) : t ∈ Set.Ico s z := ⟨h.1,h.2.trans_lt sz⟩
  have same : k = l := by
    rcases lt_trichotomy k l with c|c|c
    · exact (q.one_open f lane lk c lr start last seen
        (fun t h => ⟨one.live t (at₁ t h),one.alone t (at₁ t h)⟩)
        (fun t h => ⟨two.live t (at₂ t h),two.alone t (at₂ t h)⟩)).elim
    · exact c
    exact (q.one_open f lane ll c kr start last seen
      (fun t h => ⟨two.live t (at₂ t h),two.alone t (at₂ t h)⟩)
      (fun t h => ⟨one.live t (at₁ t h),one.alone t (at₁ t h)⟩)).elim
  subst same
  rcases lt_trichotomy w z with c|c|c
  · exact (one.gone (two.live w ⟨(le_self_add.trans_lt sw).le,c⟩)).elim
  · exact c
  exact (two.gone (one.live z ⟨(le_self_add.trans_lt sz).le,c⟩)).elim

/-- Every loss between slot 2 and slot 18 follows, by at most 310 dwells, a loss from a strictly wider
block, or belongs to a member that has been open on one side ever since slot 2. -/
structure LateSeed (e : j.RecoveryWindow) (r : Rims j.s) (v : Time)
    (G : ℕ → ℕ → Time → Prop) : Prop where
  cover : ∀ k, r.L ≤ k → k < r.R → ∀ w ≤ slot j v 18, lossAt j e.y k (slot j v 2) w → ∃ n, G n k w
  size : ∀ n k w, slot j v 2 < w → w ≤ slot j v 18 → G n k w → n ≤ 21
  step : ∀ n k w, slot j v 2 < w → w ≤ slot j v 18 → G n k w →
    (∃ w' ≤ w, w ≤ w'+310*j.s.high ∧ (w' ≤ slot j v 2 ∨ ∃ k', ∃ m > n, G m k' w')) ∨
      (r.L ≤ k ∧ k < r.R ∧ ∃ side, SeedAt j e.y k side (slot j v 2) w)

/-- A loss with no earlier one behind it, at least 308 dwells after slot 2. -/
def source (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (side : Bool) (z : Time) : Prop :=
  slot j v 2+308*j.s.high < z ∧ ∃ k, r.L ≤ k ∧ k < r.R ∧ SeedAt j e.y k side (slot j v 2) z

theorem LateSeed.ends {G} (h : e.LateSeed r v G) (f : ℕ) :
    ∀ n k w, w ≤ slot j v 18 → 22 ≤ n+f → G n k w →
      w ≤ slot j v 2+308*j.s.high+(f:Time)*(310*j.s.high) ∨
      ∃ side z, e.source r v side z ∧ z ≤ w ∧ w ≤ z+(f:Time)*(310*j.s.high) := by
  induction f with
  | zero =>
    intro n k w top fuel g
    rcases le_or_gt w (slot j v 2) with early|late
    · exact .inl (early.trans (le_self_add.trans le_self_add))
    have := h.size n k w late top g
    omega
  | succ f ih =>
    intro n k w top fuel g
    rcases le_or_gt w (slot j v 2+308*j.s.high) with early|late
    · exact .inl (early.trans le_self_add)
    have more : (f:Time)*(310*j.s.high)+310*j.s.high = ((f+1:ℕ):Time)*(310*j.s.high) := by
      push_cast; ring
    rcases h.step n k w (le_self_add.trans_lt late) top g with ⟨w',le,near₀,out⟩|⟨lk,kr,side,one⟩
    · have back : w' ≤ slot j v 2+308*j.s.high+(f:Time)*(310*j.s.high) ∨
          ∃ side z, e.source r v side z ∧ z ≤ w' ∧ w' ≤ z+(f:Time)*(310*j.s.high) := by
        rcases out with o|⟨k',m,big,o⟩
        · exact .inl (o.trans (le_self_add.trans le_self_add))
        exact ih m k' w' (le.trans top) (by omega) o
      rcases back with b|⟨side,z,src,zw,wz⟩
      · refine .inl (near₀.trans ((add_le_add_left b _).trans (le_of_eq ?_)))
        rw [add_assoc,more]
      refine .inr ⟨side,z,src,zw.trans le,near₀.trans ((add_le_add_left wz _).trans (le_of_eq ?_))⟩
      rw [add_assoc,more]
    exact .inr ⟨side,w,⟨late,k,lk,kr,one⟩,le_rfl,le_self_add⟩

/-- Of the five blocks of three slots from slot 3 to slot 17, one is free of losses. -/
theorem LateSeed.three {G} (h : e.LateSeed r v G) (q : e.Urgent i v a b) (f : funded j.s)
    (lane : e.Lane r) (seen : e.planted r a (slot j v 17+3700*j.s.high)) :
    ∃ c < 5, ∀ i ≤ 2, ¬e.hit r v (3*c+3+i) := by
  by_contra! all
  have found (c) (hc : c < 5) : ∃ side z w, e.source r v side z ∧ z ≤ w ∧
      w ≤ z+6820*j.s.high ∧ slot j v (3*c+3) < w ∧ w ≤ slot j v (3*c+6) := by
    obtain ⟨i,hi,k,lk,kr,w,date,sw,gone,c₀,sc,cw,old⟩ := all c hc
    have base : slot j v 2 ≤ slot j v (3*c+3+i) := slot_mono j v (by omega)
    have lo : slot j v (3*c+3) < w := (slot_mono j v (by omega)).trans_lt date.1
    have hi' : w ≤ slot j v (3*c+6) := date.2.trans (slot_mono j v (by omega))
    have top : w ≤ slot j v 18 := hi'.trans (slot_mono j v (by omega))
    obtain ⟨n,g⟩ := h.cover k lk kr w top
      ⟨base.trans_lt date.1,sw,gone,c₀,base.trans sc,cw,old⟩
    have price : ((22:ℕ):Time)*(310*j.s.high) = 6820*j.s.high := by push_cast; ring
    rcases h.ends 22 n k w top (by omega) g with stop|⟨side,z,src,zw,wz⟩
    · exfalso
      refine absurd ((slot_mono j v (show 3 ≤ 3*c+3 by omega)).trans_lt lo) (not_lt.mpr (stop.trans ?_))
      rw [price,slot_step j v 2,add_assoc,←add_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
    exact ⟨side,z,w,src,zw,price ▸ wz,lo,hi'⟩
  choose! S Z W src zw wz lo hi using found
  have fence : v+51190*j.s.high ≤ slot j v 2 := by
    unfold slot
    rw [show v+45490*j.s.high+((2:ℕ):Time)*(54475*j.s.high) = v+154440*j.s.high by push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have brief : slot j v 2+308*j.s.high ≤ slot j v 17+3700*j.s.high :=
    add_le_add (slot_mono j v (by omega)) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have last : slot j v 2+308*j.s.high ≤ v+60000000*j.s.high := by
    unfold slot
    rw [show v+45490*j.s.high+((2:ℕ):Time)*(54475*j.s.high)+308*j.s.high = v+154748*j.s.high by
      push_cast; ring]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have apart (c c') (hc : c+2 ≤ c') (hc' : c' < 5) : S c ≠ S c' := by
    intro same
    obtain ⟨la,k,lk,kr,one⟩ := src c (by omega)
    obtain ⟨lb,k',lk',kr',two⟩ := src c' hc'
    rw [←same] at two
    have eq := q.one_seed f lane fence last (fun n o t y => seen n o t ⟨y.1,y.2.trans brief⟩)
      lk kr lk' kr' la lb one two
    have up : Z c' ≤ slot j v (3*c+6) := eq ▸ (zw c (by omega)).trans (hi c (by omega))
    refine absurd (lo c' hc') (not_lt.mpr ((wz c' hc').trans ?_))
    refine le_trans ?_ (slot_mono j v (show 3*c+7 ≤ 3*c'+3 by omega))
    rw [slot_step j v (3*c+6)]
    exact add_le_add up (mul_le_mul_of_nonneg_right (by norm_num) zero_le)
  have a₀ := apart 0 2 (by omega) (by omega)
  have a₁ := apart 0 4 (by omega) (by omega)
  have a₂ := apart 2 4 (by omega) (by omega)
  cases x₀ : S 0 <;> cases x₁ : S 2 <;> cases x₂ : S 4 <;> simp_all
end RecoveryWindow
end Stage

namespace GTargets
open Stage Stage.RecoveryWindow Fifteen

/-- Input 1 as a local fact about slots 2 to 17, with forged mark timers allowed. -/
def LateSeedL : Prop :=
  ∀ (g : Goal) (j : Stage (Assembly.receiver.design g) g.val), j.startBirth →
    ∀ (e : j.RecoveryWindow), need e → ∀ {i v a b r}, e.Remaining i v a b r →
      ¬nearTipL e → ¬wide e → ¬e.lit v → ∃ r', e.Lane r' ∧ 130 ≤ r'.L ∧ r'.R+130 ≤ j.s.Q ∧
        e.planted r' a (slot j v 17+3700*j.s.high) ∧ ∃ G, e.LateSeed r' v G

/-- The earlier form, which allows no source, implies this one. -/
theorem seed_of_late (h : LateL) : LateSeedL := by
  intro g j init e req i v a b r rem tip w dark
  obtain ⟨r',shape,l,hr,out,G,blame⟩ := h g j init e req rem tip w dark
  have far : slot j v 18 ≤ slot j v 26 := slot_mono j v (by omega)
  refine ⟨r',shape,l,hr,fun k o z y => out k o z ⟨y.1,y.2.trans ?_⟩,G,
    ⟨fun k lk kr w hw => blame.cover k lk kr w (hw.trans far),
      fun n k w lo hw => blame.size n k w lo (hw.trans far),
      fun n k w lo hw g₀ => .inl (blame.step n k w lo (hw.trans far) g₀)⟩⟩
  refine le_trans ?_ (show purged j.A (slot j v 25) ≤ _ from
    le_self_add.trans (after_rounds.trans le_self_add))
  change _ ≤ slot j v 25+5700*j.s.high
  exact add_le_add (slot_mono j v (by omega)) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)

theorem three_of_seed (h : LateSeedL) : ThreeL := by
  intro g j init e req i v a b r rem tip w dark
  obtain ⟨r',shape,l,hr,out,G,seed⟩ := h g j init e req rem tip w dark
  obtain ⟨c,hc,free⟩ := seed.three rem.toUrgent (Stage.paid (Assembly.receiver.room g) j) shape out
  refine ⟨r',shape,l,hr,3*c+2,by omega,fun k o z y => out k o z ⟨y.1,y.2.trans
    (add_le_add_left (slot_mono j v (by omega)) _)⟩,fun i hi => ?_⟩
  exact free i hi

theorem actual_of_seed (one : LateSeedL) (two : LongClocks) (three : NearTipL) (four : WideStrike) :
    actualOn ‹_› := actual_of_three (three_of_seed one) two three four
end GTargets
end
end Gacs.Paper.Frontier
#print axioms Gacs.Paper.Frontier.GTargets.actual_of_seed
#print axioms Gacs.Paper.Frontier.GTargets.seed_of_late
