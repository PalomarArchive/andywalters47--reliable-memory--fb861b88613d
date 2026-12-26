module

public import Middle22.Dates
public import Mine.TracesSpan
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

namespace Gacs.Paper.Frontier.Stage
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen Gap15 Fifteen
open scoped Classical ENNReal
noncomputable section
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i k m n : ℕ} {a b c g o s t u v w z E : Time}
  {r : Rims j.s}

namespace RecoveryWindow
variable {e : j.RecoveryWindow}

/-- The member of pitch k stands on the centre at its last age and is under an order to retire, or it stands on another
exit site, the inner neighbour has crossed, and a long run of marks lies behind it. Only such a member ends its work
period by leaving; elsewhere the order is lifted by the neighbour that has crossed. -/
def centreOrder (e : j.RecoveryWindow) (k : ℕ) (t : Time) : Prop :=
  (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true ∧
    (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val = j.s.U-1 ∧
    ((j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).addr.val = center j.s ∨
      Control.expelled (j.readControl (Seventeen.baseAt j.A e.y k) t))

theorem centreOrder.near {e : j.RecoveryWindow} {k : ℕ} {t : Time} (h : e.centreOrder k t) :
    Control.midway j.s (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).addr.val := by
  rcases h.2.2 with h|h
  · rw [h]; exact Control.midway_center j.s
  rw [congrArg (fun c => c.addr.val) (j.fields.actor (j.h (Seventeen.baseAt j.A e.y k) t))]
  exact h.2.2.1

/-- Whoever is not doomed at an age above U-2Q does not retire. -/
theorem no_centreOrder {e : j.RecoveryWindow} {k : ℕ} {t : Time}
    (h : ¬((j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).doomed = true ∧
      j.s.U-2*j.s.Q < (j.fields.repair (j.h (Seventeen.baseAt j.A e.y k) t)).age.val)) : ¬e.centreOrder k t := by
  rintro ⟨doom,age,-⟩
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  have size : 0 < j.s.Q := by have := (stages j.s).1; omega
  exact h ⟨doom,by omega⟩

/-- A band member is read at t and gone at w, by T, and not under an order to retire. -/
structure CentreLoss (e : j.RecoveryWindow) (r : Rims j.s) (v T : Time) (k : ℕ) (t w : Time) : Prop where
  lo : r.L ≤ k
  hi : k < r.R
  act : PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w
  live : member j.A (Seventeen.baseAt j.A e.y k) t
  gone : ¬member j.A (Seventeen.baseAt j.A e.y k) w
  start : dawn j v ≤ t
  stop : w ≤ T
  calm : ¬e.centreOrder k t

theorem dusk_room55 (j : Stage p d) (v : Time) : dusk55 j v ≤ v+60000000*j.s.high :=
  add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
include q f init big

theorem Urgent.old_young55 (on : k < j.s.Q) (hi : t ≤ dusk55 j v) :
    Seventeen.young j.A (Seventeen.baseAt j.A e.y k) (v+45560*j.s.high) t := fun z z₀ z₁ no live =>
  (Nat.le_add_right _ _).trans_lt (q.after_early f init big on
    ⟨(add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans z₀,
      z₁.trans (hi.trans (dusk_room55 j v))⟩ no live)

/-- Links between two members of the row last while both live. -/
theorem Urgent.link_stays55 (on : k+1 < j.s.Q) (lo : dawn j v ≤ z) (zt : z ≤ t) (hi : t ≤ dusk55 j v)
    (left : ∀ o ∈ Set.Icc z t, member j.A (Seventeen.baseAt j.A e.y k) o)
    (right : ∀ o ∈ Set.Icc z t, member j.A (Seventeen.baseAt j.A e.y (k+1)) o)
    (link : joint j.A e.y z k) : joint j.A e.y t k := by
  have hi' := hi.trans (dusk_room55 j v)
  have test₀ := q.early_tests (k:=k) (by omega) hi'
  have test₁ := q.early_tests on hi'
  have age₀ := q.old_young55 f init big (k:=k) (by omega) hi
  have age₁ := q.old_young55 f init big on hi
  obtain ⟨s,hs⟩ : ∃ s : Time, s+41*j.s.high = z := by
    obtain ⟨D,hD⟩ := exists_add_of_le lo
    refine ⟨v+51159*j.s.high+D,?_⟩
    rw [hD]; unfold dawn; ring
  have sz : s ≤ z := hs ▸ le_self_add
  have base : v+45560*j.s.high+2*j.s.high ≤ s := by
    refine le_of_add_le_add_right (a:=41*j.s.high) ?_
    rw [hs]
    refine le_trans ?_ lo
    unfold dawn
    calc v+45560*j.s.high+2*j.s.high+41*j.s.high = v+45603*j.s.high := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have low : v+45560*j.s.high ≤ s := le_self_add.trans base
  by_cases all₀ : ∀ o ∈ Set.Icc s z, member j.A (Seventeen.baseAt j.A e.y k) o
  · by_cases all₁ : ∀ o ∈ Set.Icc s z, member j.A (Seventeen.baseAt j.A e.y (k+1)) o
    · have run₀ : MemberRun j.A (Seventeen.baseAt j.A e.y k) s t := ⟨j.ground,sz.trans zt,fun o h => by
          rcases le_total o z with l|l
          · exact all₀ o ⟨h.1,l⟩
          exact left o ⟨l,h.2⟩,fun o h => test₀.check (.inl rfl) (low.trans h.1) h.2⟩
      have run₁ : MemberRun j.A (Seventeen.baseAt j.A e.y (k+1)) s t := ⟨j.ground,sz.trans zt,fun o h => by
          rcases le_total o z with l|l
          · exact all₁ o ⟨h.1,l⟩
          exact right o ⟨l,h.2⟩,fun o h => test₁.check (.inl rfl) (low.trans h.1) h.2⟩
      rw [←forward_site] at run₁
      exact joint_contact.mpr (Lasting.permanent f run₀ run₁ hs.le zt (joint_contact.mp link))
    push Not at all₁
    obtain ⟨o,ho,no⟩ := all₁
    obtain ⟨dir,u,a,oa,az,-,run,fresh,-⟩ := reborn f (tests_narrow test₁ le_rfl zt)
      (young_narrow age₁ le_rfl zt) (right z ⟨le_rfl,zt⟩) (low.trans ho.1) ho.2 no
    have back := prior_site j.A e.y k
    refine joint_back.mpr (link_holds f ⟨j.ground,az.trans zt,fun o h => ?_,
      fun o h => test₁.check (.inl rfl) (low.trans (ho.1.trans (oa.le.trans h.1))) h.2⟩ fresh
      (base.trans (ho.1.trans oa.le)) (back.symm ▸ test₀) (back.symm ▸ age₀) ⟨az,zt⟩ (joint_back.mp link)
      (back.symm ▸ left))
    rcases le_total o z with l|l
    · exact run.live o ⟨h.1,l⟩
    exact right o ⟨l,h.2⟩
  push Not at all₀
  obtain ⟨o,ho,no⟩ := all₀
  obtain ⟨dir,u,a,oa,az,-,run,fresh,-⟩ := reborn f (tests_narrow test₀ le_rfl zt)
    (young_narrow age₀ le_rfl zt) (left z ⟨le_rfl,zt⟩) (low.trans ho.1) ho.2 no
  have back := forward_site j.A e.y k
  refine joint_contact.mpr (link_holds f ⟨j.ground,az.trans zt,fun o h => ?_,
    fun o h => test₀.check (.inl rfl) (low.trans (ho.1.trans (oa.le.trans h.1))) h.2⟩ fresh
    (base.trans (ho.1.trans oa.le)) (back.symm ▸ test₁) (back.symm ▸ age₁) ⟨az,zt⟩ (joint_contact.mp link)
    (back.symm ▸ right))
  rcases le_total o z with l|l
  · exact run.live o ⟨h.1,l⟩
  exact left o ⟨l,h.2⟩

variable (lane : e.Bay r) (seen : e.planted r c (dusk55 j v))
include lane seen

omit f init big lane in
theorem Urgent.outer55 (on : k < j.s.Q) (out : k < r.L ∨ r.R ≤ k) (lo : dawn j v ≤ z) (hi : z ≤ dusk55 j v) :
    member j.A (Seventeen.baseAt j.A e.y k) z := by
  refine (seen k ⟨on,out⟩ z ⟨?_,hi⟩).1
  exact (le_self_add.trans (q.land.near.le.trans (q.land.drySide.le.trans
    (le_self_add.trans (dawn_late j v))))).trans lo

variable {T : Time} (Td : T ≤ dusk55 j v)
include Td

omit f init big seen lane in
theorem Urgent.loss_test55 (h : e.CentreLoss r v T k t w) (dz : v+45560*j.s.high ≤ z) (zt : z ≤ t) :
    guard j.M j.h (Seventeen.baseAt j.A e.y k) z true :=
  (q.early_tests (h.hi.trans_le r.inside) (((h.act.before.le.trans h.stop).trans Td).trans (dusk_room55 j v))).check
    (.inl rfl) dz zt

omit f init big seen in
/-- At its last read a lost member has a spent die timer and is not tied on both sides. -/
theorem Urgent.loss_ready55 (h : e.CentreLoss r v T k t w) :
    j.dieLeft (Seventeen.baseAt j.A e.y k) t = 1 ∧ ¬(e.tied (k-1) t ∧ e.tied k t) := by
  have ll := lane.l
  have kl := h.lo
  have live := h.live
  have guard' := q.loss_test55 Td h ((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans
    h.start) le_rfl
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
  have ready := final_bill die one
  refine ⟨ready,?_⟩
  rintro ⟨⟨ma,-,ja⟩,⟨-,mb,jb⟩⟩
  have sides (s : Bool) : j.contact (Seventeen.baseAt j.A e.y k) s t ∧
      member j.A (near j.A (Seventeen.baseAt j.A e.y k) s) t := by
    cases s
    · obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
      rw [Nat.add_sub_cancel] at ma ja
      exact ⟨joint_back.mp ja,by rw [prior_site]; exact ma⟩
    exact ⟨joint_contact.mp jb,by rw [forward_site]; exact mb⟩
  rcases why with ⟨s,blocked,_⟩|⟨_,s,_,apart,_⟩
  · exact blocked (backed_side guard' (sides s).1 (sides s).2)
  have pair := (actual_pair (portal:=j.portal) (fun _ => rfl) j.ground guard' (sides s).1).1
  exact apart ⟨pair.1,pair.2⟩

omit seen in
/-- A lost member had been there for 46 dwells. -/
theorem Urgent.loss_held55 (h : e.CentreLoss r v T k t w) (near₀ : t ≤ z+46*j.s.high) (zt : z ≤ t) :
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
  have := last_margin run full.ge (q.loss_ready55 lane Td h).1
  exact this.not_ge (near₀.trans (add_le_add za.le (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))

omit seen in
/-- In every two of its last dwells it was once not tied on both sides. -/
theorem Urgent.loss_wide55 (h : e.CentreLoss r v T k t w)
    (near₀ : t ≤ z+46*j.s.high) (zt : z+2*j.s.high ≤ t) :
    ∃ o ∈ Set.Icc z (z+2*j.s.high), ¬(e.tied (k-1) o ∧ e.tied k o) := by
  by_contra! all
  have ll := lane.l
  have kl := h.lo
  have low : v+45560*j.s.high ≤ z := by
    refine le_of_add_le_add_right (a:=46*j.s.high) (le_trans ?_ (h.start.trans near₀))
    unfold dawn
    rw [add_assoc,←add_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) z t := ⟨j.ground,le_self_add.trans zt,
    fun o ho => q.loss_held55 f init big lane Td h (near₀.trans (add_le_add_left ho.1 _)) ho.2,
    fun o ho => q.loss_test55 Td h (low.trans ho.1) ho.2⟩
  have full := tied_price (run.during le_rfl le_self_add zt) le_rfl (fun o ho s => by
    obtain ⟨⟨-,-,ja⟩,⟨-,-,jb⟩⟩ := all o ⟨ho.1,ho.2.le⟩
    cases s
    · obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
      exact joint_back.mp ja
    exact joint_contact.mp jb)
  have := last_margin (run.during le_self_add zt le_rfl) full.ge (q.loss_ready55 lane Td h).1
  exact this.not_ge (near₀.trans (add_le_add le_self_add (mul_le_mul_of_nonneg_right (by norm_num) zero_le)))

variable (gd : dawn j v+j.s.high ≤ g)
  (old : ∀ k t w, r.L ≤ k → k < r.R → g < w → w ≤ T → e.original v k w →
    PhysicalRead j.A (Seventeen.baseAt j.A e.y k) t w → ¬e.centreOrder k t)
include gd old

omit gd old in
/-- A refill lost by T is such a loss. -/
theorem Urgent.refill_loss55 (kl : r.L ≤ k) (kr : k < r.R) (hw : w ≤ T) (h : e.Refill v k a t w) :
    e.CentreLoss r v T k t w := by
  have wd := hw.trans Td
  exact ⟨kl,kr,h.act,h.run.live t ⟨h.run.first,le_rfl⟩,h.gone,h.after.le.trans h.run.first,hw,
    no_centreOrder (q.calm_holds f init big lane kl kr (wd.trans (dusk_room55 j v))
      (fun n o z y => seen n o z ⟨y.1,y.2.trans wd⟩) h t ⟨h.run.first,le_rfl⟩)⟩

/-- A band member away later was lost in between. -/
theorem Urgent.loss_between55 (kl : r.L ≤ k) (kr : k < r.R) (lo : g ≤ z) (zo : z ≤ o)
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
      (.inl rfl) (((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans dz).trans zw.le)
      le_rfl) sw (fun y h => alive y h.1 h.2)
    refine ⟨t,w,⟨kl,kr,act,mem,dead,?_,wT,old k t w kl kr (lo.trans_lt zw) wT org act⟩,zw,wo,
      fun y h => alive y h.1 h.2⟩
    exact (lt_of_add_lt_add_right (((gd.trans lo).trans_lt zw).trans act.short)).le
  obtain ⟨a,t,h⟩ := q.refill_of_fall f init big kr (wd.trans (dusk_room55 j v))
    ⟨sw,dead,z,dz,zw,fun y h => alive y h.1 h.2⟩ org
  have calm := q.calm_holds f init big lane kl kr (wd.trans (dusk_room55 j v))
    (fun n o z y => seen n o z ⟨y.1,y.2.trans wd⟩) h t ⟨h.run.first,le_rfl⟩
  exact ⟨t,w,⟨kl,kr,h.act,h.run.live t ⟨h.run.first,le_rfl⟩,h.gone,h.after.le.trans h.run.first,wT,no_centreOrder calm⟩,zw,wo,
    fun y h => alive y h.1 h.2⟩

/-- A member not about to die lives 41 more dwells. -/
theorem Urgent.lives55 (kl : r.L ≤ k) (kr : k < r.R) (lo : g ≤ z) (zo : z ≤ o)
    (hi : o ≤ T) (short : o < z+42*j.s.high) (live : member j.A (Seventeen.baseAt j.A e.y k) z)
    (awake : (j.cell (j.A.h (Seventeen.baseAt j.A e.y k) z)).2.death.dying = false) :
    member j.A (Seventeen.baseAt j.A e.y k) o := by
  by_contra no
  have on : k < j.s.Q := kr.trans_le r.inside
  obtain ⟨t,w,h,zw,wo,alive⟩ := q.loss_between55 f init big lane seen Td gd old kl kr lo zo hi live no
  have wT := h.stop
  have paid := j.no_announcement awake
  have ready := (q.loss_ready55 lane Td h).1
  rcases le_total t z with l|l
  · have same : j.dieLeft (Seventeen.baseAt j.A e.y k) z = j.dieLeft (Seventeen.baseAt j.A e.y k) t := by
      unfold dieLeft; rw [h.act.held z l zw]
    omega
  have tw := h.act.before
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) z t := ⟨j.ground,l,
    fun y hy => alive y ⟨hy.1,hy.2.trans_lt tw⟩,
    fun y hy => (q.early_tests on ((wT.trans Td).trans (dusk_room55 j v))).check (.inl rfl)
      (((add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans
        (le_self_add.trans (gd.trans lo))).trans hy.1) (hy.2.trans tw.le)⟩
  have := j.depth_credit run ((tw.le.trans wo).trans_lt short)
  omega

/-- A broken tie is the loss of one of its two pitches. -/
theorem Urgent.tie_cut55 (kl : r.L ≤ k+1) (kr : k < r.R) (lo : g ≤ z) (zo : z ≤ o)
    (hi : o ≤ T) (link : e.tied k z) (cut : ¬e.tied k o) :
    ∃ n t w, (n = k ∨ n = k+1) ∧ e.CentreLoss r v T n t w ∧ z < w ∧ w ≤ o := by
  by_contra! none
  have hh := lane.h
  have stay {n : ℕ} (hn : n = k ∨ n = k+1) (live : member j.A (Seventeen.baseAt j.A e.y n) z) :
      ∀ y ∈ Set.Icc z o, member j.A (Seventeen.baseAt j.A e.y n) y := by
    intro y hy
    by_cases band : r.L ≤ n ∧ n < r.R
    · by_contra no
      obtain ⟨t,w,h,zw,wy,-⟩ := q.loss_between55 f init big lane seen Td gd old band.1 band.2 lo hy.1 (hy.2.trans hi) live no
      exact (none n t w hn h zw).not_ge (wy.trans hy.2)
    exact q.outer55 seen (by omega) (by omega) (le_self_add.trans (gd.trans (lo.trans hy.1))) ((hy.2.trans hi).trans Td)
  have left := stay (.inl rfl) link.1
  have right := stay (.inr rfl) link.2.1
  exact cut ⟨left o ⟨zo,le_rfl⟩,right o ⟨zo,le_rfl⟩,
    q.link_stays55 f init big (by omega) (le_self_add.trans (gd.trans lo)) zo (hi.trans Td) left right link.2.2⟩

/-- A band member younger than six dwells is tied to a donor that was there before it. -/
theorem Urgent.birth55 (kl : r.L ≤ k) (kr : k < r.R) (lo : g+20*j.s.high ≤ E) (hi : E ≤ T)
    (live : member j.A (Seventeen.baseAt j.A e.y k) E) (oE : o ≤ E) (young : E ≤ o+6*j.s.high)
    (gone : ¬member j.A (Seventeen.baseAt j.A e.y k) o) :
    ∃ a ≤ E, (∀ z ∈ Set.Icc a E, member j.A (Seventeen.baseAt j.A e.y k) z) ∧
      (∃ u < a, ∀ z ∈ Set.Ico u a, ¬member j.A (Seventeen.baseAt j.A e.y k) z) ∧
      ((e.tied (k-1) E ∧ ∃ u < a, ∀ z ∈ Set.Icc u E, member j.A (Seventeen.baseAt j.A e.y (k-1)) z) ∨
        (e.tied k E ∧ ∃ u < a, ∀ z ∈ Set.Icc u E, member j.A (Seventeen.baseAt j.A e.y (k+1)) z)) := by
  have ll := lane.l
  have hh := lane.h
  have on : k < j.s.Q := by omega
  have low : g+14*j.s.high ≤ o := by
    refine le_of_add_le_add_right (a:=6*j.s.high) (le_trans (le_of_eq ?_) (lo.trans young))
    ring
  have base : v+45560*j.s.high ≤ g :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) v).trans (le_self_add.trans gd)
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
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have ou : g+13*j.s.high ≤ u := by
    refine le_of_add_le_add_right (a:=j.s.high) (le_trans (le_of_eq ?_) ((low.trans oa.le).trans born.short.le))
    ring
  have test' := tests_narrow test (base.trans (le_self_add.trans ou)) le_rfl
  obtain ⟨s,_,-,-,-,⟨-,u',u'a,au',give⟩,-,meet⟩ := Entrance.before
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
  have keep {n : ℕ} (on' : n < j.s.Q) (eq : near j.A (Seventeen.baseAt j.A e.y k) s = Seventeen.baseAt j.A e.y n) :
      ∀ z ∈ Set.Icc u' E, member j.A (Seventeen.baseAt j.A e.y n) z := by
    intro z hz
    rw [eq] at can
    by_cases band : r.L ≤ n ∧ n < r.R
    · exact q.lives55 f init big lane seen Td gd old band.1 band.2 early hz.1 (hz.2.trans hi) (hz.2.trans_lt quick)
        ((actor_kind _).symm.trans can.1) can.2.2.2.2.2.2.1
    exact q.outer55 seen on' (by omega) (le_self_add.trans (gd.trans (early.trans hz.1))) (hz.2.trans hi')
  have da : dawn j v ≤ a := le_self_add.trans (gd.trans (early.trans u'a.le))
  refine ⟨a,aE,born.held,⟨u,born.before,away⟩,?_⟩
  cases s
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
    have left := keep (n:=n) (by omega) (prior_site j.A e.y n)
    rw [Nat.add_sub_cancel]
    exact .inl ⟨⟨left E ⟨u'a.le.trans aE,le_rfl⟩,live,q.link_stays55 f init big on da aE hi'
      (fun z h => left z ⟨u'a.le.trans h.1,h.2⟩) born.held (joint_back.mpr meet)⟩,u',u'a,left⟩
  have right := keep (n:=k+1) (by omega) (forward_site j.A e.y k)
  exact .inr ⟨⟨live,right E ⟨u'a.le.trans aE,le_rfl⟩,q.link_stays55 f init big (by omega) da aE hi'
    born.held (fun z h => right z ⟨u'a.le.trans h.1,h.2⟩) (joint_contact.mpr meet)⟩,u',u'a,right⟩
end
end RecoveryWindow
end
end Gacs.Paper.Frontier.Stage
