module

public import Gacs.Paper.Frontier.HueTimer
public import Gacs.Paper.Frontier.TraverseShadow
public import Gacs.Paper.Frontier.HueKin

/-! §§14.6, 21.3, 21.12. A newborn front cell is safe. It meets the other color within 22 upper dwells of its birth, reads it as a germ
within 26, and keeps the mark up to the read of its loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} (r : Stage p δ) {x y : ℤ} {a b t w : Time} {j d : Bool}

/-- Near x and on [a,w] an arm or a member has the color d. -/
def Tame (r : Stage p δ) (x : ℤ) (d : Bool) (a w : Time) : Prop :=
  ∀ z, |z-x| ≤ 5*(r.M.B:ℤ) → ∀ q, a ≤ q → q ≤ w → (r.data z q).core.val.color ≠ d → ¬Kind.solid (r.data z q).kind

theorem side_dist (near : Ten.nearSide r.M.B x j y) : |y-x| ≤ 2*(r.M.B:ℤ) := by
  rw [abs_le]
  cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega

theorem side_back (near : Ten.nearSide r.M.B x j y) : Ten.nearSide r.M.B y (!j) x := by
  cases j <;> simp only [Ten.nearSide,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at near ⊢ <;> omega

/-- A dormant cell of the other color beside a standing germ is a germ after one upper dwell, for at least three more. -/
theorem sleeper_wakes (init : r.startBirth) (up : r.s.n ≠ 0) (late : 4*r.M.P.upper < a)
    (guard : ∀ z, |z-x| ≤ 6*(r.M.B:ℤ) → ∀ q ≤ a+4*r.M.P.upper, Fourteen.guard r.M r.h z q true)
    (near : Ten.nearSide r.M.B x j y) (lat : (r.data y a).kind = .latent)
    (on : ∀ q, a ≤ q → q ≤ a+4*r.M.P.upper → r.present y q)
    (germ : ∀ q, a < q+r.M.P.upper → q ≤ a+4*r.M.P.upper → (r.data x q).kind = .germ ∧ (r.data x q).core.val.color = d)
    (hue : ∀ q, a < q+r.M.P.upper → q ≤ a+4*r.M.P.upper → r.present y q → (r.data y q).core.val.color ≠ d)
    (tame : ∀ q, a < q+r.M.P.upper → q ≤ a+4*r.M.P.upper → Tame r x d q q)
    (lo : a+r.M.P.upper ≤ t) (hi : t ≤ a+4*r.M.P.upper) : (r.data y t).kind = .germ := by
  have H0 : (0:ℝ) ≤ (r.M.P.upper:ℝ) := NNReal.coe_nonneg _
  have dist := side_dist r near
  have width : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  let P := fun (n : ℕ) (z : Control.D r.s) => (n = 0 ∧ z.kind = .latent) ∨ (Control.reserve z (48-n) ∧ z.kind = .germ)
  obtain ⟨n,_,k,still⟩ : r.fundedAt y a t P := Stage.pay_calls P (le_self_add.trans lo)
    (fun q _ h => guard y (by omega) q (h.trans hi)) (.inl ⟨rfl,lat⟩)
    (fun _ z h => by rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> decide) (by
      intro v av vt _ q qv lag _ step n paid old
      have top := vt.trans hi
      have few : n+1 < 45 := Stage.budget45 (a:=a) (t:=v)
        (top.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)) (by push_cast; exact paid)
      have early := av.trans lag
      have qt := qv.le.trans top
      have here : r.present y q := (p.present _ _).mpr (by
        change (r.data y q).kind ≠ .vac
        rcases old with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> decide)
      right
      rcases old with ⟨rfl,sleep⟩|⟨paid',g⟩
      swap
      · rw [show 48-n = 48-(n+1)+1 from by omega] at paid'
        exact step.keeps_germ g paid' (by omega)
      obtain ⟨gx,cx⟩ := germ q early qt
      have see := eye r (guard y (by omega) q qt) here (by rw [gx]; simp [Kind.live]) (side_back r near)
      have face := (germ_face init (fun u uq => guard x (by simp) u (uq.trans qt)) gx).1
      have odd : strange (r.inputAt y q) := by
        refine ⟨!j,by rw [see]; exact gx,fun like => hue q early qt here ?_⟩
        unfold alike at like
        rw [see,face] at like
        exact like.trans cx
      have none (k : Bool) (ad : (r.inputAt y q).adjacent k = true) :
          ¬Seventeen.offer (Control.read (r.inputAt y q)) k ∧ ∀ g, ¬extRequest (r.inputAt y q) k g := by
        have no (o : Seventeen.offer (Control.read (r.inputAt y q)) k ∨ ∃ g, extRequest (r.inputAt y q) k g) : False := by
          obtain ⟨z,zn,zo,zs⟩ := solid_order r init (fun z hz u uq => guard z (by have := abs_sub_le z y x; omega) u (uq.trans qt)) o
          obtain ⟨on',_⟩ := Stage.nearby ad
          have own : Ten.nearSide r.M.B y k (Ten.shift y k r.M.B) := Traverse.frontNear (j:=r) (by simpa using width)
          have same : z = Ten.shift y k r.M.B := Traverse.single (j:=r) zn own here zo on'
          subst same
          have zd := side_dist r zn
          refine tame q early qt _ (by have := abs_sub_le (Ten.shift y k r.M.B) y x; omega) q le_rfl le_rfl ?_ zs
          rw [←Stage.nearby_hue up ad]
          exact hue q early qt here
        exact ⟨fun o => no (.inl o),fun g o => no (.inr ⟨g,o⟩)⟩
      have out := (p.present _ _).mp (on v av.le top)
      have g : (r.data y v).kind = .germ := by
        have w := wakes sleep odd none
        unfold Awake at w
        rw [←step.kind] at w
        exact w.resolve_left out
      refine ⟨(step.wakes_fresh sleep g fun k ad don wish => ?_).weaken (by omega),g⟩
      obtain ⟨seen,eq⟩ := Stage.nearby ad
      rw [eq] at don wish ⊢
      have kd : |Ten.shift y k r.M.B-y| ≤ (r.M.B:ℤ) := by cases k <;> simp [Ten.shift]
      have back : r.M.P.upper < q-r.M.P.upper := by
        rw [lt_tsub_iff_right]
        rw [←NNReal.coe_lt_coe] at late early ⊢
        push_cast at late early ⊢
        linarith
      have split : q-r.M.P.upper+r.M.P.upper = q := tsub_add_cancel_of_le (by
        rw [lt_tsub_iff_right] at back
        exact (le_self_add.trans back.le))
      obtain ⟨u,_,_,prev⟩ := Traverse.priorEffect (j:=r) back split.le
        (fun u hu => guard _ (by have := abs_sub_le (Ten.shift y k r.M.B) y x; omega) u (hu.2.trans qt)) seen
        (fun f => Kind.noConfusion (f.1.symm.trans don))
      exact prev.bidRoom don wish)
  rcases k with ⟨n0,_⟩|⟨_,g⟩
  · obtain ⟨v,av,vt,_,sw,_⟩ := Traverse.stamp (j:=r) lo (fun q h => guard y (by omega) q (h.2.trans hi)) (on t (le_self_add.trans lo) hi)
    exact (still n0 v av vt sw).elim
  exact g

/-- F4. A newborn cell of color d is not lost to a germ while it faces the other color on side j. -/
theorem young_safe (init : r.startBirth) (up : r.s.n ≠ 0) (late : 4*r.M.P.upper < b) (bw : b ≤ w)
    (guard : ∀ z, |z-x| ≤ 6*(r.M.B:ℤ) → ∀ q ≤ w, Fourteen.guard r.M r.h z q true)
    (born : Ten.birth r.M.L r.h x b)
    (on : ∀ q, b ≤ q → q ≤ w → r.present x q) (soft : ∀ q, b ≤ q → q ≤ w → ¬Kind.solid (r.data x q).kind)
    (own : ∀ q, b ≤ q → q ≤ w → (r.data x q).core.val.color = d)
    (odd : ∀ q, b ≤ q → q ≤ w → ∀ y, Ten.nearSide r.M.B x j y → r.present y q → (r.data y q).core.val.color ≠ d)
    (tame : Tame r x d b w) (lat : (r.data x w).kind = .latent) (dying : (r.data x w).death.dying = true) :
    hueMark (r.inputAt x w) j := by
  have H0 : (0:ℝ) ≤ (r.M.P.upper:ℝ) := NNReal.coe_nonneg _
  have width : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  have pos : 0 < r.M.P.upper := r.M.P.pos.trans_le r.M.P.ordered
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  have two : 2*r.M.P.upper < b := (mul_le_mul_of_nonneg_right (by norm_num) zero_le).trans_lt late
  have one : r.M.P.upper < b := (le_mul_of_one_le_left zero_le (by norm_num)).trans_lt two
  have site (q : Time) (qw : q ≤ w) := guard x (by simp) q qw
  have sw : switch r.h x b := by
    obtain ⟨on,w,left,off⟩ := born
    exact .inr ⟨w,left,fun e => off (e ▸ on)⟩
  -- the cell is a germ for 29 dwells, so the loss is later
  have far : b+29*r.M.P.upper < w := by
    by_contra no
    have no := not_lt.mp no
    rcases le_total (b+r.M.P.upper) w with l|l
    · have g := newborn_germ r two (fun z hz a aw => guard z (by omega) a aw) born l no
      exact Kind.noConfusion (g.symm.trans lat)
    obtain ⟨s,⟨m,mb,span⟩,off⟩ := born.2
    obtain ⟨q,hq,qb⟩ := exists_between (max_lt mb (tsub_lt_self (zero_le.trans_lt one) pos))
    have mq := (le_max_left _ _).trans_lt hq
    have bq : b < q+r.M.P.upper := tsub_lt_iff_right one.le |>.mp ((le_max_right _ _).trans_lt hq)
    have there := retired_old r (q:=q) (v:=w) (z:=x) (by
        rw [←NNReal.coe_lt_coe] at late bq ⊢
        push_cast at late bq ⊢
        linarith) (fun z hz a aw => guard z (by omega) a aw) (on w bw le_rfl) dying lat (qb.le.trans bw) (by
        rw [←NNReal.coe_le_coe] at l ⊢
        rw [←NNReal.coe_lt_coe] at bq
        push_cast at l bq ⊢
        linarith)
    apply off
    change r.M.L.present (r.h x q) at there
    rwa [span q mq qb] at there
  let T := b+26*r.M.P.upper
  have Tw : T ≤ w := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans far.le
  have T29 : T ≤ b+29*r.M.P.upper := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have germ (q : Time) (lo : b+r.M.P.upper ≤ q) (hi : q ≤ T) : (r.data x q).kind = .germ :=
    newborn_germ r two (fun z hz a aq => guard z (by omega) a (aq.trans (hi.trans Tw))) born lo (hi.trans T29)
  have face (q : Time) (lo : b ≤ q) (hi : q ≤ w) : Facing r x j q := fun y near there => by
    rw [own q lo hi]; exact (odd q lo hi y near there).symm
  by_cases seen : ∃ q t, b ≤ q ∧ q < t ∧ t ≤ T ∧ Follows (r.inputAt x q) (r.data x t) ∧ ((r.inputAt x q).side j).2.kind = .germ
  · obtain ⟨q,t,bq,qt,tT,step,see⟩ := seen
    have tw := tT.trans Tw
    have bt := bq.trans qt.le
    have here := on q bq (qt.le.trans tw)
    have mark : hueMark (r.inputAt x q) j := .inl ⟨see,facing_mark r init
      (fun z hz a aq => guard z (by omega) a (aq.trans (qt.le.trans tw))) (face q bq (qt.le.trans tw)) see⟩
    have now : (r.data x t).kind = .germ := by
      have out := (p.present _ _).mp (on t bt tw)
      have soft' := soft t bt tw
      by_contra no
      have fresh : Control.firstRead (r.data x b) :=
        Stage.initialized (Stage.late_valid one (site b bw) born) born
      have split : b-r.M.P.upper+r.M.P.upper = b := tsub_add_cancel_of_le one.le
      have low : r.M.P.upper < b-r.M.P.upper := by rw [lt_tsub_iff_right,←two_mul]; exact two
      obtain ⟨n,paid,o,_⟩ := Traverse.reserve (j:=r) (t:=q) sw low split.le
        (fun z hz a ha => guard z (by omega) a (ha.2.trans (qt.le.trans tw))) fresh bq ((qt.le.trans tT).trans T29)
      have few : n < 45 := Stage.budget45 ((qt.le.trans tT).trans T29) paid
      rcases o with ⟨_,f⟩|⟨paid',g⟩
      · exact no (step.kind.trans (Control.instant f))
      rw [show 48-n = 48-(n+1)+1 from by omega] at paid'
      exact no (step.keeps_germ g paid' (by omega)).2
    have held : hueHeld (r.data x t) j :=
      (held_marks _ _ (Control.marks_write step ((p.present _ _).mp here) (.inl now)) j).mpr mark
    obtain ⟨v,vt,tick,eq,last⟩ := Thirteen.latest reg.right reg.finite x t
    have bv : b ≤ v := last b bt sw
    have same : r.data x t = r.data x v := congrArg (fun s => (r.cell s).2) eq
    rw [same] at now held
    exact held_mark r init (vt.trans tw) (fun z hz q qw => guard z (by omega) q qw) (.inl now) held
      (fun q lo hi => on q (bv.trans lo) hi) (fun q lo hi => soft q (bv.trans lo) hi)
      (fun q hi _ new => face q (bv.trans (new tick).le) hi) (face w bw le_rfl)
  exfalso
  have dark : Dark r x j b T := by
    intro q t bq qt tT step
    have qw := (qt.le.trans tT).trans Tw
    refine (side_real r).resolve_right ?_
    rintro ⟨y,near,there,live,eq⟩
    refine seen ⟨q,t,bq,qt,tT,step,?_⟩
    rw [eq]
    by_contra no
    have := side_dist r near
    exact tame y (by omega) q bq qw (odd q bq qw y near there) ⟨live,no⟩
  -- a germ on that side which stands for two dwells is read
  have hidden (y : ℤ) (a : Time) (near : Ten.nearSide r.M.B x j y) (lo : b+r.M.P.upper ≤ a) (hi : a+2*r.M.P.upper ≤ T)
      (shown : ∀ q, a ≤ q → q ≤ a+2*r.M.P.upper → (r.data y q).kind = .germ) : False := by
    have ba : b ≤ a := le_self_add.trans lo
    have eq : a+r.M.P.upper+r.M.P.upper = a+2*r.M.P.upper := by ring
    obtain ⟨v,q,av,vt,qv,lag,here,step,_⟩ := last_call r (x:=x) (a:=a+r.M.P.upper) (t:=a+2*r.M.P.upper)
      (one.trans_le (ba.trans le_self_add)) eq.le (fun q hq => site q (hq.trans (hi.trans Tw)))
      (on _ (ba.trans le_self_add) (hi.trans Tw))
      (fun f => Kind.noConfusion ((germ _ (lo.trans le_self_add) hi).symm.trans f.1))
    have aq : a ≤ q := (lt_of_add_lt_add_right (av.trans lag)).le
    have g := shown q aq (qv.le.trans vt)
    have vac := dark q _ (ba.trans aq) (qv.trans_le vt) hi step
    rw [eye r (site q ((qv.le.trans vt).trans (hi.trans Tw))) here (by rw [g]; simp [Kind.live]) near,g] at vac
    exact Kind.noConfusion vac
  let m₀ := b+17*r.M.P.upper
  have five : m₀+5*r.M.P.upper = b+22*r.M.P.upper := by unfold m₀; ring
  have end₀ : m₀+5*r.M.P.upper ≤ T := by
    rw [five]; exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  have meet : Traverse.encounter r x j m₀ (m₀+5*r.M.P.upper) := by
    refine Traverse.force (two.le.trans le_self_add) (fun z hz q hq => guard z (by omega) q (hq.2.trans (end₀.trans Tw))) le_rfl le_rfl
      (fun q lo hi => on q (le_self_add.trans lo) (hi.trans (end₀.trans Tw))) fun _ q lo hi => ?_
    have hiT := hi.trans end₀
    have g := germ q ((add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _).trans lo) hiT
    exact ⟨r.ground.letters _ (by change (r.data x q).kind.live; rw [g]; simp [Kind.live]),
      launched (r:=r) two T29 (fun z hz a aT => guard z (by omega) a (aT.trans Tw)) born
        (fun a lo hi => on a lo (hi.trans Tw)) dark lo hiT⟩
  obtain ⟨m,⟨lo,hi⟩,_,y,near,there⟩ := meet
  have mw := hi.trans (end₀.trans Tw)
  have yd := side_dist r near
  have low : b+2*r.M.P.upper ≤ m := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans lo
  rcases life r (T:=b+2*r.M.P.upper) there with all|⟨c,bc,cm,fresh,_⟩
  swap
  · -- y is newborn, so it is a germ long enough
    have cT : c+r.M.P.upper+2*r.M.P.upper ≤ T := by
      have h := cm.trans (hi.trans five.le)
      unfold T
      rw [←NNReal.coe_le_coe] at h ⊢
      push_cast at h ⊢
      linarith
    refine hidden y (c+r.M.P.upper) near (add_le_add_left (le_self_add.trans bc.le) _) cT fun q lo hi => ?_
    refine newborn_germ r (two.trans_le (le_self_add.trans bc.le)) (fun z hz a aq => guard z ?_ a (aq.trans (hi.trans (cT.trans Tw)))) fresh lo ?_
    · have := abs_sub_le z y x; omega
    refine hi.trans (le_trans (le_of_eq (by ring)) (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num : (3:Time) ≤ 29) zero_le) _))
  -- y is old; at the first read it is dormant, so it wakes
  have ends : b+12*r.M.P.upper ≤ m := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans lo
  have mT := hi.trans end₀
  have t5 : b+5*r.M.P.upper ≤ T := add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  obtain ⟨v,q,av,vt,qv,lag,here,step,_⟩ := last_call r (x:=x) (a:=b+4*r.M.P.upper) (t:=b+5*r.M.P.upper)
    (one.trans_le le_self_add) (le_of_eq (by ring)) (fun q hq => site q (hq.trans (t5.trans Tw))) (on _ le_self_add (t5.trans Tw))
    (fun f => Kind.noConfusion ((germ _ (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _) t5).symm.trans f.1))
  have q3 : b+3*r.M.P.upper < q := by
    have h := av.trans lag
    rw [←NNReal.coe_lt_coe] at h ⊢
    push_cast at h ⊢
    linarith
  have q5 : q ≤ b+5*r.M.P.upper := qv.le.trans vt
  have q9 : q+4*r.M.P.upper ≤ b+12*r.M.P.upper := by
    rw [←NNReal.coe_le_coe] at q5 ⊢
    push_cast at q5 ⊢
    linarith
  have bq : b ≤ q := le_self_add.trans q3.le
  have b2 : b+2*r.M.P.upper ≤ q := (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _).trans q3.le
  have qw := (q5.trans t5).trans Tw
  have yon (a : Time) (lo : q ≤ a) (hi : a ≤ q+4*r.M.P.upper) : r.present y a :=
    all a ⟨b2.trans lo,(hi.trans q9).trans ends⟩
  have sleep : (r.data y q).kind = .latent := by
    by_contra no
    have live : (r.data y q).kind.live := ⟨(p.present _ _).mp (yon q le_rfl le_self_add),no⟩
    have vac := dark q _ bq (qv.trans_le vt) t5 step
    rw [eye r (site q qw) here live near] at vac
    exact live.1 vac
  have q4T : q+4*r.M.P.upper ≤ T := (q9.trans ends).trans mT
  have back (a : Time) (h : q < a+r.M.P.upper) : b+r.M.P.upper ≤ a := by
    have h := q3.trans h
    rw [←NNReal.coe_lt_coe] at h
    rw [←NNReal.coe_le_coe]
    push_cast at h ⊢
    linarith
  refine hidden y (q+r.M.P.upper) near (back _ (lt_of_lt_of_le (lt_add_of_pos_right _ pos) le_self_add)) ?_ fun a lo hi => ?_
  · refine le_trans ?_ q4T
    refine le_trans (le_of_eq (by ring : q+r.M.P.upper+2*r.M.P.upper = q+3*r.M.P.upper)) ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _
  refine sleeper_wakes r (x:=x) (d:=d) (j:=j) init up (late.trans_le bq) (fun z hz a aq => guard z hz a (aq.trans (q4T.trans Tw))) near sleep yon
    (fun a h k => ⟨germ a (back a h) (k.trans q4T),own a (le_self_add.trans (back a h)) (k.trans (q4T.trans Tw))⟩)
    (fun a h k there => odd a (le_self_add.trans (back a h)) (k.trans (q4T.trans Tw)) y near there)
    (fun a h k z hz u lo hi => tame z hz u ((le_self_add.trans (back a h)).trans lo) (hi.trans (k.trans (q4T.trans Tw)))) lo ?_
  refine hi.trans ?_
  refine le_trans (le_of_eq (by ring : q+r.M.P.upper+2*r.M.P.upper = q+3*r.M.P.upper)) ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _

#print axioms sleeper_wakes
#print axioms young_safe
end
end Gacs.Paper.Frontier.Cradle.Splice
