module

public import Bind22.AgeOwnA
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

/-! Ages of own members between the strike and dawn. Every own member of a pitch that is not sore is near a safe age,
dwell by dwell from v+140 on: it stood a dwell before, or was born from an own neighbour. A sore donor is replaced by
the first pitch behind it that is not sore (`own_reach_w`). -/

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

section
variable (q : e.Urgent i v c b) (f : funded j.s) (init : j.startBirth) (big : 400000000 ≤ p.plan.R)
  (clear : e.nearClear r) (seen : e.planted r c (dusk55 j v)) {lo hi W D : ℕ} {Tc : Time}
include q f init big clear seen

/-- Within the dwell after Tc, between v+140 and dawn: an own member of a pitch that is not sore, which stood at Tc or was
born since from the side `dir`, is safe, with 66 more steps for each pitch up to the end of the range on that side. -/
theorem Urgent.own_lineage_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2)
    (c0 : v+140*j.s.high ≤ Tc)
    (J : ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ Tc →
      e.Own_w k y → Safe_w j.s D (spot j (Seventeen.baseAt j.A e.y k) y).age.on)
    (dir : Bool) :
    ∀ n k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi ≤ k+n else k ≤ lo+n) → Tc ≤ s → s ≤ Tc+j.s.high →
      s ≤ dawn j v → e.Own_w k s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+132+66*n) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have pos : 0 < j.s.high := j.M.P.pos.trans_le j.M.P.ordered
  have wide (z : Time) : z+j.s.high ≤ z+2*j.s.high := by
    rw [two_mul,←add_assoc]; exact le_self_add
  have far88 (z : Time) : z+j.s.high < z+88*j.s.high :=
    add_lt_add_right (lt_mul_of_one_lt_left pos (by norm_num)) _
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
      s ≤ Tc+j.s.high → s ≤ dawn j v → e.Own_w k s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+132+66*(n-1)) (spot j (Seventeen.baseAt j.A e.y k) s).age.on) →
      ∀ k s, lo ≤ k → k ≤ hi → ¬e.sore k → (if dir then hi ≤ k+n else k ≤ lo+n) → Tc ≤ s →
      s ≤ Tc+j.s.high → s ≤ dawn j v → e.Own_w k s →
      (member j.A (Seventeen.baseAt j.A e.y k) Tc ∨
        ∃ u x, Tc < x ∧ Restored j.A (Seventeen.baseAt j.A e.y k) dir u x s) →
      Safe_w j.s (D+132+66*n) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
    intro n IH k s kl kh ns meas Tcs sT1 sd own alt
    have mem := (own_iff_w.mp own).1
    have on : k < j.s.Q := by omega
    have s6 := sd.trans six
    by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
    · have r6 := q.early_steady_w on base24 Tcs (sT1.trans (wide Tc)) s6 m0 mem
      have own0 := (q.own_move_w f on base24 Tcs (sT1.trans_lt (far88 Tc)) s6 m0 mem).mpr own
      exact ((J k Tc kl kh ns base60 le_rfl own0).step (on_lt (spot j _ Tc).age) (on_lt (spot j _ s).age) r6).mono
        (by omega)
    obtain ⟨u,x,Tx,born⟩ := alt.resolve_left m0
    have xs := born.ordered
    have ux := born.before
    have xd := xs.trans sd
    have x6 := xd.trans six
    have new : member j.A (Seventeen.baseAt j.A e.y k) x := born.held x ⟨le_rfl,xs⟩
    have test := first_tests q.hit q.room on s6
    obtain ⟨prun,meet⟩ := born.parent j.ground (j.protocol f) test (base23.trans_lt Tx) xs
    have x24 : v+24*j.s.high ≤ x := base24.trans Tx.le
    have ownx := (q.own_move_w f on x24 xs ((sT1.trans (add_le_add_left Tx.le _)).trans_lt (far88 x)) s6 new
      mem).mpr own
    obtain ⟨off,downer⟩ := q.own_donor_w f on ((stride (by norm_num) v).trans (c0.trans Tx.le)) x6 born ownx
    have u24 : v+24*j.s.high ≤ u := by
      refine le_of_add_le_add_right (a:=j.s.high) (le_trans ?_ ((c0.trans Tx.le).trans born.short.le))
      rw [add_assoc,←add_one_mul]
      exact stride (by norm_num) v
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
      · rcases q.own_reach_w f hiQ endL endR close kl kh inside (c0.trans Tx.le) xd born ownx sd' fl with safe|
          ⟨m,y,ml,mh,far,good,between,yx,xy,owny,r50⟩
        · exact safe.mono (by omega)
        have my := (own_iff_w.mp owny).1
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
          · exact (J m y ml mh nsm y60 yT owny).mono (by omega)
          have Ty := (lt_of_not_ge yT).le
          by_cases mm : member j.A (Seventeen.baseAt j.A e.y m) Tc
          · have r := q.early_steady_w onm base24 Ty (yT1.trans (wide Tc)) y6 mm my
            have ownm := (q.own_move_w f onm base24 Ty (yT1.trans_lt (far88 Tc)) y6 mm my).mpr owny
            exact ((J m Tc ml mh nsm base60 le_rfl ownm).step (on_lt (spot j _ Tc).age) (on_lt (spot j _ y).age) r).mono
              (by omega)
          obtain ⟨dm,um,xm,Txm,xmy,bornm,-,-,-⟩ := reborn f
            (tests_narrow (first_tests q.hit q.room onm y6) base23 le_rfl) (yg m onm nsm y y6) my le_rfl Ty mm
          have meas' : if dir then hi+1 ≤ m+n else m+1 ≤ lo+n := by
            cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] at far meas ⊢ <;> omega
          by_cases same : dm = dir
          · subst same
            exact (IH m y ml mh nsm meas' Ty yT1 yd owny (.inr ⟨um,xm,Txm,bornm⟩)).mono (by omega)
          have flip : dm = !dir := by cases dir <;> cases dm <;> simp_all
          subst flip
          have xmd := xmy.trans yd
          have newm : member j.A (Seventeen.baseAt j.A e.y m) xm := bornm.held xm ⟨le_rfl,xmy⟩
          have ownxm := (q.own_move_w f onm (base24.trans Txm.le) xmy
            ((yT1.trans (add_le_add_left Txm.le _)).trans_lt (far88 xm)) y6 newm my).mpr owny
          have insm : if !dir then m < hi else lo < m := by
            cases dir <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
              at far ⊢ <;> omega
          have bad := between (Support.walk (!dir) m 1) (by
            cases dir <;> simp only [Support.walk,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
              ite_true] at far ⊢ <;> omega)
          rcases q.own_reach_w f hiQ endL endR close ml mh insm (c0.trans Txm.le) xmd bornm ownxm bad.1 bad.2
            with safe|⟨m2,y2,m2l,m2h,far2,good2,between2,y2x,xy2,own2,-⟩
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
          have my2 := (own_iff_w.mp own2).1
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
        refine IH _ x dl.1 dl.2.1 sd' dl.2.2.1 Tx.le xT1 xd
          ((q.own_move_w f on' u24 ux.le (born.short.trans (far88 u)) x6 (own_iff_w.mp downer).1 dx).mp downer) ?_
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
theorem Urgent.own_slab_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2) (span : hi ≤ lo+W)
    (c0 : v+140*j.s.high ≤ Tc)
    (J : ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ Tc →
      e.Own_w k y → Safe_w j.s D (spot j (Seventeen.baseAt j.A e.y k) y).age.on)
    (kl : lo ≤ k) (kh : k ≤ hi) (ns : ¬e.sore k) (Tcs : Tc ≤ s) (sT1 : s ≤ Tc+j.s.high) (sd : s ≤ dawn j v)
    (own : e.Own_w k s) :
    Safe_w j.s (D+132+66*W) (spot j (Seventeen.baseAt j.A e.y k) s).age.on := by
  have mem := (own_iff_w.mp own).1
  have on : k < j.s.Q := by omega
  have base23 : v+23*j.s.high ≤ Tc := (stride (by norm_num) v).trans c0
  have bTc : b ≤ Tc := q.land.drySide.le.trans (le_self_add.trans c0)
  have s6 : s ≤ v+60000000*j.s.high := sd.trans (stride (by norm_num) v)
  by_cases m0 : member j.A (Seventeen.baseAt j.A e.y k) Tc
  · exact q.own_lineage_w f init big clear seen hiQ endL endR close c0 J false W k s kl kh ns
      (by simp only [Bool.false_eq_true,ite_false]; omega) Tcs sT1 sd own (.inl m0)
  have yg : Seventeen.young j.A (Seventeen.baseAt j.A e.y k) Tc s := by
    intro z z₀ z₁ no live
    exact (Nat.le_add_right _ _).trans_lt (q.mild_young f init big on ns (bTc.trans z₀) (z₁.trans s6) no live)
  obtain ⟨dir,u,x,Tx,-,born,-,-,-⟩ := reborn f (tests_narrow (first_tests q.hit q.room on s6) base23 le_rfl) yg
    mem le_rfl Tcs m0
  exact q.own_lineage_w f init big clear seen hiQ endL endR close c0 J dir W k s kl kh ns
    (by cases dir <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega) Tcs sT1 sd own
    (.inr ⟨u,x,Tx,born⟩)

/-- From v+140 on, dwell by dwell. -/
theorem Urgent.own_run_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2) (span : hi ≤ lo+W) :
    ∀ N : ℕ, ∀ k y, lo ≤ k → k ≤ hi → ¬e.sore k → v+60*j.s.high ≤ y → y ≤ v+140*j.s.high+(N:Time)*j.s.high →
      y ≤ dawn j v → e.Own_w k y →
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
    have := q.own_slab_w f init big clear seen hiQ endL endR close span
      (Tc:=v+140*j.s.high+(N:Time)*j.s.high) le_self_add
      (fun k y kl kh ns y₀ y₁ m => ih k y kl kh ns y₀ y₁ (y₁.trans (late.trans yd)) m) kl kh ns late
      (by rw [Nat.cast_succ,add_one_mul,←add_assoc] at y₁; exact y₁) yd mem
    exact this.mono (by rw [Nat.mul_succ]; omega)

/-- Between v+140 and dawn every own member of a pitch of the range that is not sore is within 152000000 steps
of a safe age. -/
theorem Urgent.own_safe_w (hiQ : hi < j.s.Q) (endL : lo = 0 ∨ flank (j:=j) r lo)
    (endR : hi+1 = j.s.Q ∨ flank (j:=j) r hi) (close : ∀ {y z t u}, hitAt j.s j.L j.h e.y e.a false y t → hitAt j.s j.L j.h e.y e.a false z u →
      |y-z| < 11*(j.s.B:ℤ)+2*((j.s.B:ℤ)/10)-(j.s.B:ℤ)/2) (span : hi ≤ lo+43)
    (kl : lo ≤ k) (kh : k ≤ hi) (ns : ¬e.sore k) {y : Time} (y₀ : v+140*j.s.high ≤ y) (yd : y ≤ dawn j v)
    (mem : e.Own_w k y) :
    Safe_w j.s 152000000 (spot j (Seventeen.baseAt j.A e.y k) y).age.on := by
  have len : y ≤ v+140*j.s.high+((51060:ℕ):Time)*j.s.high := by
    refine yd.trans (le_of_eq ?_)
    unfold dawn
    push_cast
    ring
  exact (q.own_run_w f init big clear seen hiQ endL endR close span 51060 k y kl kh ns
    ((stride (by norm_num) v).trans y₀) len yd mem).mono (by omega)
end
end
end Gacs.Paper.Frontier.Stage.RecoveryWindow
