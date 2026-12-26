module

public import Short22.EarlyRow
public import Bind22.WallAges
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

/-! Ages between the strike and dawn. Every member of a pitch that is not sore is near a safe age, dwell by dwell from
v+140 on: it stood a dwell before, or was born from a neighbour. A sore donor is replaced by the first pitch behind it
that is not sore (`Reach_w`). That the donor is in the row is `Home_w`. -/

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

/-- The donor of a birth at a pitch that is not sore, between v+140 and dawn, is in the row. -/
def Home_w (e : j.RecoveryWindow) (v : Time) : Prop :=
  ∀ k dir u x s, k < j.s.Q → ¬e.sore k → v+140*j.s.high ≤ x → x ≤ dawn j v →
    Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s → onward j.s k dir

/-- A birth at a pitch that is not sore from a sore donor: the newborn is within 60 steps of a boundary age, or of
the age, less than 60 dwells before, of a member of the first pitch behind the donor that is not sore or is a flank. -/
def Reach_w (e : j.RecoveryWindow) (r : Rims j.s) (v : Time) (lo hi : ℕ) : Prop :=
  ∀ k dir u x s, lo ≤ k → k ≤ hi → ¬e.sore k → v+140*j.s.high ≤ x → x ≤ dawn j v →
    Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s → onward j.s k dir →
    e.sore (Support.walk dir k 1) → ¬flank (j:=j) r (Support.walk dir k 1) →
    Safe_w j.s 60 (spot j (Seventeen.baseAt j.A e.y k) x).age.on ∨
    ∃ m y, lo ≤ m ∧ m ≤ hi ∧ (if dir then k+2 ≤ m else m+2 ≤ k) ∧ (¬e.sore m ∨ flank (j:=j) r m) ∧
      (∀ l, (if dir then k < l ∧ l < m else m < l ∧ l < k) → e.sore l ∧ ¬flank (j:=j) r l) ∧
      y < x ∧ x ≤ y+60*j.s.high ∧ member j.A (Seventeen.baseAt j.A e.y m) y ∧
      round j.s.U 60 (spot j (Seventeen.baseAt j.A e.y m) y).age.on (spot j (Seventeen.baseAt j.A e.y k) x).age.on

section
variable (q : e.Urgent i v c b)
include q

/-- A member of a row pitch at two dates less than 88 dwells apart, after v+24, was one in between. -/
theorem Urgent.early_conv_w {α β : Time} (on : k < j.s.Q) (lo : v+24*j.s.high ≤ α) (l : α ≤ β)
    (short : β < α+88*j.s.high) (hi : β ≤ v+60000000*j.s.high)
    (first : member j.A (Seventeen.baseAt j.A e.y k) α) (last : member j.A (Seventeen.baseAt j.A e.y k) β) :
    ∀ w ∈ Set.Icc α β, member j.A (Seventeen.baseAt j.A e.y k) w := by
  have test := first_tests q.hit q.room on hi
  exact still_member (j:=j) (x:=Seventeen.baseAt j.A e.y k) (E:=v+23*j.s.high) (α:=α) (β:=β)
    (by
      refine le_trans ?_ le_add_self
      exact le_mul_of_one_le_left zero_le (by norm_num))
    (by
      refine le_trans (le_of_eq ?_) lo
      change v+23*j.s.high+j.s.high = _
      ring)
    (fun w h => test.check (.inl rfl) h.1 h.2)
    (fun s w h => test.check (.inr ⟨s,rfl⟩) h.1 h.2) first l short last

/-- Two members of a row pitch at most two dwells apart, after v+24: ages at most six steps apart. -/
theorem Urgent.early_steady_w (on : k < j.s.Q) (lo : v+24*j.s.high ≤ s) (st : s ≤ t) (ts : t ≤ s+2*j.s.high)
    (hi : t ≤ v+60000000*j.s.high) (ms : member j.A (Seventeen.baseAt j.A e.y k) s)
    (mt : member j.A (Seventeen.baseAt j.A e.y k) t) :
    round j.s.U 6 (spot j (Seventeen.baseAt j.A e.y k) s).age.on (spot j (Seventeen.baseAt j.A e.y k) t).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have test := first_tests q.hit q.room on hi
  have all := q.early_conv_w on lo st
    (ts.trans_lt (add_lt_add_right (mul_lt_mul_of_pos_right (by norm_num) pos) _)) hi ms mt
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) s t :=
    ⟨j.ground,st,all,fun w h => test.check (.inl rfl) ((stride (by norm_num) v).trans (lo.trans h.1)) h.2⟩
  exact run_round run (n:=2) (by exact_mod_cast ts)

/-- An unstruck pitch keeps its first member up to v+140, with a safe age. -/
theorem Urgent.origin_safe_w (on : k < j.s.Q) (ok : ¬e.sore k) {y : Time} (by' : b ≤ y) (y1 : y ≤ v+140*j.s.high) :
    member j.A (Seventeen.baseAt j.A e.y k) y ∧ Safe_w j.s 322 (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have ok' : ¬e.scar k := fun h => ok (sore_of_scar h)
  have cb : c ≤ b := le_self_add.trans q.land.near.le
  have fin : v+140*j.s.high ≤ e.v := (stride (by norm_num) v).trans q.room.le
  have run : MemberRun j.A (Seventeen.baseAt j.A e.y k) b y :=
    ⟨j.ground,by',fun t h => q.no_loss on ok' h.1 (h.2.trans y1),
      fun t h => q.tested on ok' (cb.trans h.1) ((h.2.trans y1).trans fin)⟩
  have len : y ≤ b+((160:ℕ):Time)*j.s.high := by
    have h := y1.trans (add_le_add_left q.land.room _)
    rw [add_assoc,←add_mul,show (20:Time)+140=160 by norm_num] at h
    push_cast
    exact h
  have rr := run_round run len
  have young := q.initial_age ⟨cb,le_rfl⟩ on
  change (spot j (Seventeen.baseAt j.A e.y k) b).age.on+5*j.s.Q < j.s.U at young
  exact ⟨run.live y ⟨by',le_rfl⟩,_,by omega,rr⟩
end

section
variable (q : e.Urgent i v c b) (clear : e.nearClear r) (seen : e.planted r c (dusk55 j v))
include q clear seen

/-- A flank pitch holds a member with a safe age at every date up to dawn. -/
theorem Urgent.flank_safe_w (fl : flank (j:=j) r k) {y : Time} (by' : b ≤ y) (y1 : y ≤ dawn j v) :
    member j.A (Seventeen.baseAt j.A e.y k) y ∧ Safe_w j.s 0 (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have cy : c ≤ y := (le_self_add.trans q.land.near.le).trans by'
  have six : y ≤ v+60000000*j.s.high := y1.trans (stride (by norm_num) v)
  have dd : y ≤ dusk55 j v := y1.trans (stride (by norm_num) v)
  have young := q.near_age clear fl ⟨cy,six.trans q.room.le⟩ six (fun n o w h => seen n o w ⟨h.1,h.2.trans dd⟩)
  change (spot j (Seventeen.baseAt j.A e.y k) y).age.on+4*j.s.Q < j.s.U at young
  exact ⟨(seen k fl y ⟨cy,dd⟩).1,_,young,.inl ⟨by omega,by omega⟩⟩
end

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.planted r c (dusk55 j v)) {lo hi W D : ℕ} {Tc : Time}
include q f init big clear seen

/-- Within the dwell after Tc, between v+140 and dawn: a member of a pitch that is not sore, which stood at Tc or was
born since from the side `dir`, is safe, with 66 more steps for each pitch up to the end of the range on that side. -/
theorem Urgent.early_lineage_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (home : Home_w e v) (reach : Reach_w e r v lo hi)
    (c0 : v+140*j.s.high ≤ Tc)
    (J : ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ Tc →
      member j.A (Seventeen.baseAt j.A e.y k) y → Safe_w j.s D (spot j (Seventeen.baseAt j.A e.y k) y).age.on)
    (dir : Bool) :
    ∀ n k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi ≤ k+n else k ≤ lo+n) → Tc ≤ s → s ≤ Tc+j.s.high →
      s ≤ dawn j v → member j.A (Seventeen.baseAt j.A e.y k) s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+132+66*n) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide (z : Time) : z+j.s.high ≤ z+2*j.s.high := by
    rw [two_mul,←add_assoc]; exact le_self_add
  have base23 : v+23*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have base24 : v+24*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have base60 : v+60*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have bv : b ≤ v := q.land.drySide.le
  have bTc : b ≤ Tc := bv.trans (le_self_add.trans c0)
  have six : dawn j v ≤ v+60000000*j.s.high := stride (by norm_num) v
  have yg : ∀ m, m < j.s.Q → ¬e.sore m → ∀ t, t ≤ v+60000000*j.s.high →
      Seventeen.young j.A (Seventeen.baseAt j.A e.y m) Tc t := by
    intro m on ns t t6 z z₀ z₁ no live
    exact (Nat.le_add_right _ _).trans_lt (q.mild_young f init big on ns (bTc.trans z₀) (z₁.trans t6) no live)
  have core : ∀ n, (∀ k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi+1 ≤ k+n else k+1 ≤ lo+n) → Tc ≤ s →
      s ≤ Tc+j.s.high → s ≤ dawn j v → member j.A (Seventeen.baseAt j.A e.y k) s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+132+66*(n-1)) (spot j (Seventeen.baseAt j.A e.y k) s).age.on) →
      ∀ k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi ≤ k+n else k ≤ lo+n) → Tc ≤ s →
      s ≤ Tc+j.s.high → s ≤ dawn j v → member j.A (Seventeen.baseAt j.A e.y k) s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+132+66*n) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
    intro n IH k s kl kh ns meas Tcs sT1 sd mem alt
    have on : k < j.s.Q := by omega
    have s6 := sd.trans six
    by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
    · have r6 := q.early_steady_w on base24 Tcs (sT1.trans (wide Tc)) s6 m0 mem
      exact ((J k Tc kl kh ns base60 le_rfl m0).step (on_lt (spot j _ Tc).age) (on_lt (spot j _ s).age) r6).mono
        (by omega)
    obtain ⟨u,x,Tx,born⟩ := alt.resolve_left m0
    have xs := born.ordered
    have ux := born.before
    have xd := xs.trans sd
    have x6 := xd.trans six
    have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,xs⟩
    have test := first_tests q.hit q.room on s6
    obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) test (base23.trans_lt Tx) xs
    have off : onward j.s k dir := home k dir u x s on ns (c0.trans Tx.le) xd born
    have on' := walk_on_w on off
    rw [beside_walk_w off] at prun meet
    have latent := (born.born.issued new (j.protocol f).heal).1
    have away : ∀ z ∈ Set.Ico u x, ¬member j.A (Seventeen.baseAt j.A e.y k) z := by
      intro z hz mz
      have same := born.born.2.2.2 z hz
      unfold member at mz
      rw [same,latent] at mz
      exact Kind.noConfusion mz
    have inside : if dir then k < hi else lo < k := by
      by_contra no
      cases dir
      · simp only [Bool.false_eq_true,ite_false,not_lt] at no
        obtain rfl : k = lo := by omega
        rcases endL with z|fl
        · simp only [onward,Bool.false_eq_true,ite_false] at off
          omega
        exact m0 (q.flank_safe_w clear seen fl bTc ((Tcs.trans sd))).1
      simp only [ite_true,not_lt] at no
      obtain rfl : k = hi := by omega
      rcases endR with z|fl
      · simp only [onward,ite_true] at off
        omega
      exact m0 (q.flank_safe_w clear seen fl bTc ((Tcs.trans sd))).1
    have dl : lo ≤ Support.walk dir k 1 ∧ Support.walk dir k 1 ≤ hi ∧
        (if dir then hi+1 ≤ Support.walk dir k 1+n else Support.walk dir k 1+1 ≤ lo+n) ∧ 1 ≤ n := by
      cases dir <;> simp only [Support.walk,Bool.false_eq_true,ite_false,ite_true] at inside meas ⊢ <;> omega
    have dx : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x := prun.live x ⟨ux.le,le_rfl⟩
    have sib : siblings (spot j (Seventeen.baseAt j.A e.y k) x)
      (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x) dir := meet
    have r1 : round j.s.U 1 (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on
        (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
      have near₀ := Stage.near_on (sibling_offset sib)
      unfold round; omega
    have xT1 : x ≤ Tc+j.s.high := xs.trans sT1
    have r6 := q.early_steady_w on (base24.trans Tx.le) xs
      (sT1.trans ((add_le_add_left Tx.le _).trans (wide x))) s6 new mem
    have kx : Safe_w j.s (D+126+66*n) (spot j (Seventeen.baseAt j.A e.y k) x).age.on := by
      by_cases fl : flank (j:=j) r (Support.walk dir k 1)
      · exact ((q.flank_safe_w clear seen fl (bTc.trans Tx.le) xd).2.step (on_lt (spot j _ x).age)
          (on_lt (spot j _ x).age) r1).mono (by omega)
      by_cases sd' : e.sore (Support.walk dir k 1)
      · rcases reach k dir u x s kl kh ns (c0.trans Tx.le) xd born off sd' fl with safe|
          ⟨m,y,ml,mh,far,good,between,yx,xy,my,r50⟩
        · exact safe.mono (by omega)
        have onm : m < j.s.Q := by omega
        have y90 : v+80*j.s.high ≤ y := by
          refine le_of_add_le_add_right (a:=60*j.s.high) (le_trans (le_of_eq ?_) ((c0.trans Tx.le).trans xy))
          ring
        have y24 : v+24*j.s.high ≤ y := (stride (by norm_num) v).trans y90
        have y60 : v+60*j.s.high ≤ y := (stride (by norm_num) v).trans y90
        have by' : b ≤ y := bv.trans (le_self_add.trans y90)
        have yd := yx.le.trans xd
        have y6 := yd.trans six
        have yT1 := yx.le.trans xT1
        have ym : Safe_w j.s (D+66+66*n) (spot j (Seventeen.baseAt j.A e.y m) y).age.on := by
          rcases good with nsm|flm
          swap
          · exact (q.flank_safe_w clear seen flm by' yd).2.mono (by omega)
          by_cases yT : y ≤ Tc
          · exact (J m y ml mh nsm y60 yT my).mono (by omega)
          have Ty := (lt_of_not_ge yT).le
          by_cases mm : member j.A (Seventeen.baseAt j.A e.y m) Tc
          · have r := q.early_steady_w onm base24 Ty (yT1.trans (wide Tc)) y6 mm my
            exact ((J m Tc ml mh nsm base60 le_rfl mm).step (on_lt (spot j _ Tc).age) (on_lt (spot j _ y).age) r).mono
              (by omega)
          obtain ⟨dm,um,xm,Txm,xmy,bornm,-,-,-⟩ := reborn f
            (tests_narrow (first_tests q.hit q.room onm y6) base23 le_rfl) (yg m onm nsm y y6) my le_rfl Ty mm
          have meas' : if dir then hi+1 ≤ m+n else m+1 ≤ lo+n := by
            cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at far meas ⊢ <;> omega
          by_cases same : dm = dir
          · subst same
            exact (IH m y ml mh nsm meas' Ty yT1 yd my (.inr ⟨um,xm,Txm,bornm⟩)).mono (by omega)
          have flip : dm = !dir := by cases dir <;> cases dm <;> simp_all
          subst flip
          have xmd := xmy.trans yd
          have offm : onward j.s m (!dir) := home m (!dir) um xm y onm nsm (c0.trans Txm.le) xmd bornm
          have bad := between (Support.walk (!dir) m 1) (by
            cases dir <;> simp only [Support.walk,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
              ite_true] at far ⊢ <;> omega)
          have newm : member j.A (Seventeen.baseAt j.A e.y m) xm := bornm.held xm ⟨le_rfl,xmy⟩
          rcases reach m (!dir) um xm y ml mh nsm (c0.trans Txm.le) xmd bornm offm bad.1 bad.2 with safe|
            ⟨m2,y2,m2l,m2h,far2,good2,between2,y2x,xy2,my2,-⟩
          · have r := q.early_steady_w onm (base24.trans Txm.le) xmy
              (yT1.trans ((add_le_add_left Txm.le _).trans (wide xm))) y6 newm my
            exact (safe.step (on_lt (spot j _ xm).age) (on_lt (spot j _ y).age) r).mono (by omega)
          exfalso
          have eq : m2 = k := by
            by_contra ne
            by_cases mid : if dir then k < m2 else m2 < k
            · have := between m2 (by
                cases dir <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
                  at far2 mid ⊢ <;> omega)
              rcases good2 with g|g
              · exact g this.1
              exact this.2 g
            exact ns (between2 k (by
              cases dir <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
                at far far2 mid ⊢ <;> omega)).1
          subst eq
          have y2' : v+24*j.s.high ≤ y2 := by
            refine le_of_add_le_add_right (a:=60*j.s.high) (le_trans ?_ ((c0.trans Txm.le).trans xy2))
            rw [add_assoc,←add_mul]
            exact stride (by norm_num) v
          have lt : y2 < x := y2x.trans_le (xmy.trans yx.le)
          have short : x < y2+88*j.s.high := by
            calc x ≤ Tc+j.s.high := xT1
              _ < xm+j.s.high := add_lt_add_left Txm _
              _ ≤ y2+60*j.s.high+j.s.high := add_le_add_left xy2 _
              _ = y2+61*j.s.high := by ring
              _ ≤ _ := stride (by norm_num) y2
          have all := q.early_conv_w on y2' lt.le short x6 my2 new
          exact away (max y2 u) ⟨le_max_right _ _,max_lt lt ux⟩ (all _ ⟨le_max_left _ _,(max_lt lt ux).le⟩)
        exact (ym.step (on_lt (spot j _ y).age) (on_lt (spot j _ x).age) r50).mono (by omega)
      have dsafe : Safe_w j.s (D+132+66*(n-1))
          (spot j (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x).age.on := by
        refine IH _ x dl.1 dl.2.1 sd' dl.2.2.1 Tx.le xT1 xd dx ?_
        by_cases md : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) Tc
        · exact .inl md
        right
        obtain ⟨dir',u',x',Tx',x'x,born',-,-,-⟩ := reborn f
          (tests_narrow (first_tests q.hit q.room on' x6) base23 le_rfl) (yg _ on' sd' x x6) dx le_rfl Tx.le md
        by_cases same : dir' = dir
        · subst same
          exact ⟨u',x',Tx',born'⟩
        exfalso
        have flip : dir' = !dir := by cases dir <;> cases dir' <;> simp_all
        subst flip
        obtain ⟨prun',-⟩ := born'.parent j.ground (j.protocol f) (first_tests q.hit q.room on' x6)
          (base23.trans_lt Tx') x'x
        have back : onward j.s (Support.walk dir k 1) (!dir) ∧ Support.walk (!dir) (Support.walk dir k 1) 1 = k := by
          cases dir <;> simp only [onward,Support.walk,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
            ite_true] at off ⊢ <;> omega
        rw [beside_walk_w back.1,back.2] at prun'
        have kx' : member j.A (Seventeen.baseAt j.A e.y k) x' := prun'.live x' ⟨born'.before.le,le_rfl⟩
        have new' : member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) x' :=
          born'.held x' ⟨le_rfl,x'x⟩
        have latent' := (born'.born.issued new' (j.protocol f).heal).1
        have away' : ∀ z ∈ Set.Ico u' x', ¬member j.A (Seventeen.baseAt j.A e.y (Support.walk dir k 1)) z := by
          intro z hz mz
          have same := born'.born.2.2.2 z hz
          unfold member at mz
          rw [same,latent'] at mz
          exact Kind.noConfusion mz
        have lt : x' < x := by
          by_contra ge
          obtain rfl : x' = x := le_antisymm x'x (not_lt.mp ge)
          exact away' (max u u') ⟨le_max_right _ _,max_lt ux born'.before⟩
            (prun.live _ ⟨le_max_left _ _,(max_lt ux born'.before).le⟩)
        have short : x < x'+88*j.s.high := by
          calc x ≤ Tc+j.s.high := xT1
            _ < x'+j.s.high := add_lt_add_left Tx' _
            _ ≤ _ := add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _
        have all := q.early_conv_w on (base24.trans Tx'.le) lt.le short x6 kx' new
        exact away (max x' u) ⟨le_max_right _ _,max_lt lt ux⟩ (all _ ⟨le_max_left _ _,(max_lt lt ux).le⟩)
      exact (dsafe.step (on_lt (spot j _ x).age) (on_lt (spot j _ x).age) r1).mono (by omega)
    exact (kx.step (on_lt (spot j _ x).age) (on_lt (spot j _ s).age) r6).mono (by omega)
  intro n
  induction n with
  | zero =>
    refine core 0 ?_
    intro k s kl kh _ meas
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at meas <;> omega
  | succ n ih =>
    refine core (n+1) ?_
    intro k s kl kh ns meas
    refine ih k s kl kh ns ?_
    cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at meas ⊢ <;> omega

/-- One dwell before dawn. -/
theorem Urgent.early_slab_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (home : Home_w e v) (reach : Reach_w e r v lo hi) (span : hi ≤ lo+W)
    (c0 : v+140*j.s.high ≤ Tc)
    (J : ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ Tc →
      member j.A (Seventeen.baseAt j.A e.y k) y → Safe_w j.s D (spot j (Seventeen.baseAt j.A e.y k) y).age.on)
    (kl : lo ≤ k) (kh : k ≤ hi) (ns : ¬e.sore k) (Tcs : Tc ≤ s) (sT1 : s ≤ Tc+j.s.high) (sd : s ≤ dawn j v)
    (mem : member j.A (Seventeen.baseAt j.A e.y k) s) :
    Safe_w j.s (D+132+66*W) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have on : k < j.s.Q := by omega
  have base23 : v+23*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have bTc : b ≤ Tc := q.land.drySide.le.trans (le_self_add.trans c0)
  have s6 : s ≤ v+60000000*j.s.high := sd.trans (stride (by norm_num) v)
  by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
  · exact q.early_lineage_w f init big clear seen hiQ endL endR home reach c0 J false W k s kl kh ns
      (by simp only [Bool.false_eq_true,ite_false]; omega) Tcs sT1 sd mem (.inl m0)
  have yg : Seventeen.young j.A (Seventeen.baseAt j.A e.y k) Tc s := by
    intro z z₀ z₁ no live
    exact (Nat.le_add_right _ _).trans_lt (q.mild_young f init big on ns (bTc.trans z₀) (z₁.trans s6) no live)
  obtain ⟨dir,u,x,Tx,-,born,-,-,-⟩ := reborn f (tests_narrow (first_tests q.hit q.room on s6) base23 le_rfl) yg
    mem le_rfl Tcs m0
  exact q.early_lineage_w f init big clear seen hiQ endL endR home reach c0 J dir W k s kl kh ns
    (by cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega) Tcs sT1 sd mem
    (.inr ⟨u,x,Tx,born⟩)

/-- From v+140 on, dwell by dwell. -/
theorem Urgent.early_run_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (home : Home_w e v) (reach : Reach_w e r v lo hi) (span : hi ≤ lo+W) :
    ∀ N : ℕ, ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ v+140*j.s.high+(N:Time)*j.s.high →
      y ≤ dawn j v → member j.A (Seventeen.baseAt j.A e.y k) y →
      Safe_w j.s (322+(132+66*W)*N) (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have bv : b ≤ v := q.land.drySide.le
  intro N
  induction N with
  | zero =>
    intro k y kl kh ns y₀ y₁ _ _
    rw [Nat.cast_zero,zero_mul,add_zero] at y₁
    exact (q.origin_safe_w (by omega) ns (bv.trans (le_self_add.trans y₀)) y₁).2.mono (by omega)
  | succ N ih =>
    intro k y kl kh ns y₀ y₁ yd mem
    by_cases early : y ≤ v+140*j.s.high+(N:Time)*j.s.high
    · exact (ih k y kl kh ns y₀ early yd mem).mono (by
        rw [Nat.mul_succ]; omega)
    have late := (lt_of_not_ge early).le
    have := q.early_slab_w f init big clear seen hiQ endL endR home reach span
      (Tc:=v+140*j.s.high+(N:Time)*j.s.high) le_self_add
      (fun k y kl kh ns y₀ y₁ m => ih k y kl kh ns y₀ y₁ (y₁.trans (late.trans yd)) m) kl kh ns late
      (by rw [Nat.cast_succ,add_one_mul,←add_assoc] at y₁; exact y₁) yd mem
    exact this.mono (by rw [Nat.mul_succ]; omega)

/-- Target A. Between v+140 and dawn every member of a pitch of the range that is not sore is within 152000000 steps
of a safe age. -/
theorem Urgent.early_safe_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (home : Home_w e v) (reach : Reach_w e r v lo hi) (span : hi ≤ lo+43)
    (kl : lo ≤ k) (kh : k ≤ hi) (ns : ¬e.sore k) {y : Time} (y₀ : v+140*j.s.high ≤ y) (yd : y ≤ dawn j v)
    (mem : member j.A (Seventeen.baseAt j.A e.y k) y) :
    Safe_w j.s 152000000 (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have len : y ≤ v+140*j.s.high+((51060:ℕ):Time)*j.s.high := by
    refine yd.trans (le_of_eq ?_)
    unfold dawn
    push_cast
    ring
  exact (q.early_run_w f init big clear seen hiQ endL endR home reach span 51060 k y kl kh ns
    ((stride (by norm_num) v).trans y₀) len yd mem).mono (by omega)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
