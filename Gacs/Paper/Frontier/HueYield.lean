module

public import Gacs.Paper.Frontier.HueContact
public import Gacs.Paper.Frontier.HueHome

/-! §§14.6, 14.8, 21.12. The loss of a cell at a front, when an inner neighbor of the same color may still stand at the read, but is gone before the
loss. Then a cell of the same color stands on the outer side, across a gap, up to the loss. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} (r : Stage p δ) {x y z : ℤ} {a b u v w t : Time} {j J d : Bool}

theorem loss_read {x : ℤ} {a u : Time} (au : a < u) (guard : Fourteen.guard r.M r.h x u true) (on : r.present x a)
    (flat : ∀ s, a ≤ s → s < u → r.h x s = r.h x a) (off : ¬r.present x u) :
    ∃ v < u, u < v+r.M.P.upper ∧ r.present x v ∧ (r.data x v).kind = .latent ∧ Follows (r.inputAt x v) (r.data x u) ∧
      ∀ q, v ≤ q → q < u → r.h x q = r.h x v := by
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  obtain ⟨b,bu,tick,_,last⟩ := Thirteen.latest reg.right reg.finite x u
  have now : b = u := by
    refine le_antisymm bu (not_lt.mp fun lt => ?_)
    have diff : r.h x u ≠ r.h x (max a b) := fun e => off (by
      change r.M.L.present (r.h x u)
      rw [e,flat _ (le_max_left _ _) (max_lt au lt)]
      exact on)
    obtain ⟨w,low,high,sw⟩ := Thirteen.change_between reg.right (max_lt au lt).le diff
    exact (last w high sw).not_gt ((le_max_right _ _).trans_lt low)
  subst now
  obtain ⟨q,sq,next,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt au) tick
  have span (s : Time) (qs : q ≤ s) (sb : s < b) : r.h x s = r.h x q := Fourteen.throughout reg.right next qs sb
  have held : r.present x q := by
    change r.M.L.present (r.h x q)
    rw [←span _ (le_max_right a q) (max_lt au next.1),flat _ (le_max_left _ _) (max_lt au next.1)]
    exact on
  obtain ⟨v,qv,lag,near,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite sq next held guard
  have pos := r.M.P.pos
  have vb : v < b := (lt_add_of_pos_right _ (by positivity : 0 < r.M.P.lower/4)).trans_le lag
  have step := r.physical _ _ _ act
  have read : r.present x v := by
    change r.M.L.present (r.h x v)
    rw [show r.h x v = r.h x q from seen]
    exact held
  refine ⟨v,vb,near,read,?_,step,fun s vs sb => ?_⟩
  · by_contra awake
    exact off (live_stays r step read awake)
  rw [span s (qv.le.trans vs) sb]
  exact seen.symm

variable {r}

/-- A cell with a full reserve is still there after one upper dwell. -/
theorem reserve_stays (c : Control.reserve (r.data x v) 96) (vu : v ≤ u) (lag : u < v+r.M.P.upper)
    (guard : ∀ q ≤ u, Fourteen.guard r.M r.h x q true) : r.present x u := by
  let P := fun (n : ℕ) (q : Control.D r.s) => (n = 0 ∧ Control.reserve q 96) ∨ (n = 1 ∧ q.kind.live) ∨ (2 ≤ n ∧ q.kind ≠ .vac)
  have near : 2*r.M.P.upper ≤ 3*r.M.P.lower := by exact_mod_cast (limits r.s).2.2.2.2
  obtain ⟨_,_,k,_⟩ : r.fundedAt x v u P := Stage.pay_calls P vu (fun q _ h => guard q h) (.inl ⟨rfl,c⟩)
    (fun n q h => by rcases h with h|h|h; exacts [h.2.1.1,h.2.1,h.2]) (by
      intro b _ bu _ q _ _ _ step n paid old
      rcases old with ⟨rfl,h⟩|⟨rfl,h⟩|⟨n2,_⟩
      · exact .inr (.inl ⟨rfl,step.covered_live (n:=95) h⟩)
      · exact .inr (.inr ⟨le_rfl,step.remains h⟩)
      exfalso
      have n2' : (2:ℝ) ≤ n := by exact_mod_cast n2
      have pos : (0:ℝ) < r.M.P.lower := by exact_mod_cast r.M.P.pos
      rw [←NNReal.coe_le_coe] at paid near bu
      rw [←NNReal.coe_lt_coe] at lag
      push_cast at paid near lag
      nlinarith)
  exact (p.present _ _).mpr (by rcases k with h|h|h; exacts [h.2.1.1,h.2.1,h.2])

/-- The loss of a front cell z at u, read at v, by a cell x of its own color on the outer side J. -/
theorem weak_loss (init : r.startBirth) (funds : Gap15.funded r.s) (vu : v < u) (lag : u < v+r.M.P.upper)
    (guard : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → ∀ q ≤ u, Fourteen.guard r.M r.h y q true)
    (read : r.present z v) (lat : (r.data z v).kind = .latent) (step : Follows (r.inputAt z v) (r.data z u)) (gone : ¬r.present z u)
    (left : ∀ y, Ten.nearSide r.M.B z (!J) y → r.present y v →
      (r.data y v).core.val.color ≠ (r.data z v).core.val.color ∨ ∃ w, v ≤ w ∧ w ≤ u ∧ ¬r.present y w)
    (tame : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → r.present y v → (r.data y v).core.val.color ≠ (r.data z v).core.val.color →
      ¬Kind.solid (r.data y v).kind) :
    ∃ x, Ten.nearSide r.M.B z J x ∧ x ≠ Ten.shift z J r.M.B ∧ (r.data x v).kind.live ∧
      (r.data x v).core.val.color = (r.data z v).core.val.color ∧ ∀ q, v ≤ q → q ≤ u → r.present x q := by
  have vac : (r.data z u).kind = .vac := by
    by_contra h
    exact gone ((p.present _ _).mpr h)
  have early (y : ℤ) (hy : |y-z| ≤ 2*(r.M.B:ℤ)) (q : Time) (qv : q ≤ v) : Fourteen.guard r.M r.h y q true :=
    guard y hy q (qv.trans vu.le)
  obtain ⟨dying,⟨k,apart',able⟩,j,apart,cause⟩ := step.vacated lat vac
  have done {k : Bool} {x : ℤ} (near : Ten.nearSide r.M.B z k x) (there : r.present x v)
      (eq : ((r.inputAt z v).side k).2 = r.data x v) (apart : (r.inputAt z v).adjacent k = false)
      (adj : (r.inputAt z v).adjacent k = true ↔ x = Ten.shift z k r.M.B ∧ r.M.L.fits (r.h z v) (r.h x v))
      (hue : (r.data x v).core.val.color = (r.data z v).core.val.color) (res : Control.reserve (r.data x v) 96) :
      ∃ x, Ten.nearSide r.M.B z J x ∧ x ≠ Ten.shift z J r.M.B ∧ (r.data x v).kind.live ∧
        (r.data x v).core.val.color = (r.data z v).core.val.color ∧ ∀ q, v ≤ q → q ≤ u → r.present x q := by
    have stays (q : Time) (vq : v ≤ q) (qu : q ≤ u) : r.present x q :=
      reserve_stays res vq (qu.trans_lt lag) (fun a aq => guard x (side_dist r near) a (aq.trans qu))
    have e : k = J := by
      by_contra ne
      have e : k = !J := by cases k <;> cases J <;> simp_all
      subst e
      rcases left x near there with h|⟨w,vw,wu,h⟩
      · exact h hue
      exact h (stays w vw wu)
    subst e
    refine ⟨x,near,fun e => ?_,res.1,hue,stays⟩
    have := adj.mpr ⟨e,p.fits_ink r.n hue.symm⟩
    rw [apart] at this
    exact Bool.noConfusion this
  by_cases solid : Seventeen.offer (Control.read (r.inputAt z v)) j ∨ ∃ g, extRequest (r.inputAt z v) j g
  · obtain ⟨x,near,there,c⟩ := solid_order r init early solid
    have hue : (r.data x v).core.val.color = (r.data z v).core.val.color := by
      by_contra ne
      exact tame x (side_dist r near) there ne c
    have eq := eye r (early z (by simp) v le_rfl) read c.1 near
    have res := (order_calls funds solid (eq ▸ c.1)).2
    obtain ⟨x',there',near',eq',adj'⟩ := Traverse.sender (j:=r) (eq ▸ c.1 : ((r.inputAt z v).side j).2.kind.live)
    obtain rfl := Traverse.single (j:=r) near near' read there there'
    exact done near there eq apart adj' hue (eq ▸ res)
  have plain : ∀ i, ¬hueMark (r.inputAt z v) i := by
    rcases cause with o|o|o
    · exact (solid (.inl o)).elim
    · exact (solid (.inr o)).elim
    exact o.2
  obtain ⟨x,there,near,eq,adj⟩ := Traverse.sender (j:=r) able.1
  rw [eq] at able
  have hue : (r.data x v).core.val.color = (r.data z v).core.val.color := by
    by_cases germ : (r.data x v).kind = .germ
    · have like : alike (r.inputAt z v) k := by
        by_contra no
        exact plain k (.inl ⟨by rw [eq]; exact germ,no⟩)
      unfold alike at like
      rw [eq,(germ_face init (early x (side_dist r near)) germ).1] at like
      exact like.symm
    by_contra ne
    exact tame x (side_dist r near) there ne ⟨able.1,germ⟩
  exact done near there eq apart' adj hue able.reserve

/-- `sender_safe` when each place on side j was empty at some date from the read to the loss. -/
theorem sender_safe' {k : Bool} (init : r.startBirth) (late : 3*r.M.P.upper < u) (lag : u < v+r.M.P.upper) (vw : v ≤ w)
    (guard : ∀ z, |z-x| ≤ 6*(r.M.B:ℤ) → ∀ q ≤ w, Fourteen.guard r.M r.h z q true)
    (able : Control.able (r.data x v) k) (germ : (r.data x v).kind = .germ)
    (empty : ∀ y, Ten.nearSide r.M.B x j y → ∃ q, v ≤ q ∧ q ≤ u ∧ ¬r.present y q)
    (again : Traverse.encounter r x j u (u+5*r.M.P.upper))
    (on : ∀ q, v ≤ q → q ≤ w → r.present x q) (soft : ∀ q, v ≤ q → q ≤ w → ¬Kind.solid (r.data x q).kind)
    (face : ∀ q, u ≤ q → q ≤ w → Facing r x j q)
    (lat : (r.data x w).kind = .latent) : hueMark (r.inputAt x w) j := by
  have H0 : (0:ℝ) ≤ (r.M.P.upper:ℝ) := NNReal.coe_nonneg _
  have site (q : Time) (qw : q ≤ w) := guard x (by simp) q qw
  have far : v+29*r.M.P.upper < w := by
    by_contra no
    have g := germ_stays r vw (not_lt.mp no) site able germ
    exact Kind.noConfusion (g.symm.trans lat)
  obtain ⟨m,⟨um,mt⟩,_,y,near,there⟩ := again
  obtain ⟨e,ve,eu,off⟩ := empty y near
  obtain ⟨b,eb,bm,born,_,_⟩ := last_birth r.ground.regular (eu.trans um) off there
  have vb : v < b := ve.trans_lt eb
  have b2 : 2*r.M.P.upper < b := by
    rw [←NNReal.coe_lt_coe] at late vb lag ⊢
    push_cast at late vb lag ⊢
    linarith
  have dist : |y-x| ≤ 2*(r.M.B:ℤ) := side_dist r near
  have width : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  let s := b+r.M.P.upper
  have se : s+3*r.M.P.upper = b+4*r.M.P.upper := by unfold s; ring
  have ends : s+3*r.M.P.upper ≤ v+29*r.M.P.upper := by
    rw [se]
    have h := bm.trans mt
    rw [←NNReal.coe_le_coe] at h ⊢
    rw [←NNReal.coe_lt_coe] at lag
    push_cast at h lag ⊢
    linarith
  have inside := ends.trans far.le
  have vs : v ≤ s := vb.le.trans le_self_add
  have grown (q : Time) (lo : s ≤ q) (hi : q ≤ s+3*r.M.P.upper) : (r.data y q).kind = .germ := by
    refine newborn_germ r b2 (fun z hz a aq => guard z ?_ a ((aq.trans hi).trans inside)) born lo ?_
    · have := abs_sub_le z y x; omega
    refine (hi.trans se.le).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have own (q : Time) (lo : s ≤ q) (hi : q ≤ s+3*r.M.P.upper) : (r.data x q).kind = .germ :=
    germ_stays r (vs.trans lo) (hi.trans ends) (fun a aq => site a ((aq.trans hi).trans inside)) able germ
  have us : u ≤ s := lag.le.trans (add_le_add_left vb.le _)
  have held : hueHeld (r.data x (s+3*r.M.P.upper)) j := by
    refine marked_by r init ?_ (fun z hz a aq => guard z (by omega) a (aq.trans inside)) near grown (fun q lo hi => .inl (own q lo hi)) ?_
    · exact ((le_mul_of_one_le_left zero_le (by norm_num)).trans_lt late).trans_le us
    intro q lo hi
    exact face q (us.trans lo) (hi.trans inside) y near
      ((p.present _ _).mpr (by change (r.data y q).kind ≠ .vac; rw [grown q lo hi]; decide))
  have start : v ≤ s+3*r.M.P.upper := vs.trans le_self_add
  refine held_mark r init inside (fun z hz q qw => guard z (by omega) q qw) (.inl (own _ le_self_add le_rfl)) held
    (fun q lo hi => on q (start.trans lo) hi) (fun q lo hi => soft q (start.trans lo) hi) (fun q hi near' _ => face q ?_ hi) (face w (us.trans (le_self_add.trans inside)) le_rfl)
  refine us.trans ?_
  rw [←NNReal.coe_lt_coe] at near'
  rw [←NNReal.coe_le_coe]
  push_cast at near' ⊢
  linarith

/-- `front_loss` without the later meeting. -/
theorem front_loss' (init : r.startBirth) (funds : Gap15.funded r.s) (vu : v < u)
    (guard : ∀ y, |y-z| ≤ 5*(r.M.B:ℤ) → ∀ q ≤ u, Fourteen.guard r.M r.h y q true)
    (read : r.present z v) (lat : (r.data z v).kind = .latent) (step : Follows (r.inputAt z v) (r.data z u)) (gone : ¬r.present z u)
    (left : ∀ y, Ten.nearSide r.M.B z (!J) y → r.present y v →
      (r.data y v).core.val.color ≠ (r.data z v).core.val.color ∨ (r.data y v).kind = .latent)
    (tame : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → r.present y v → (r.data y v).core.val.color ≠ (r.data z v).core.val.color →
      ¬Kind.solid (r.data y v).kind) :
    ∃ x, Ten.nearSide r.M.B z J x ∧ x ≠ Ten.shift z J r.M.B ∧ r.present x v ∧
      (r.data x v).core.val.color = (r.data z v).core.val.color ∧
      (Calls r x v ∨ ((r.data x v).kind = .germ ∧ Control.able (r.data x v) J ∧ ∀ i, ¬hueMark (r.inputAt z v) i)) := by
  have vac : (r.data z u).kind = .vac := by
    by_contra h
    exact gone ((p.present _ _).mpr h)
  have early (y : ℤ) (hy : |y-z| ≤ 2*(r.M.B:ℤ)) (q : Time) (qv : q ≤ v) : Fourteen.guard r.M r.h y q true :=
    guard y (by omega) q (qv.trans vu.le)
  have close {k : Bool} {x : ℤ} (near : Ten.nearSide r.M.B z k x) : |x-z| ≤ 2*(r.M.B:ℤ) := by
    rw [abs_le]
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega
  obtain ⟨_,⟨k,_,able⟩,j,apart,cause⟩ := step.vacated lat vac
  -- the cell on side j is live
  have live : ((r.inputAt z v).side j).2.kind.live := by
    rcases cause with o|⟨g,o⟩|⟨o,_⟩
    · have m : ((r.inputAt z v).side j).2.kind = .member := o.1.1
      rw [m]; simp [Kind.live]
    · rcases side_real r (x:=z) (j:=j) (q:=v) with h|⟨_,_,_,l,eq⟩
      · exfalso
        rcases Time19.Chase.Pressure.actualSide r z v j with blank|⟨_,_,l,eq⟩
        · change ((r.inputAt z v).side j).2 = _ at blank
          have w := request_order o
          rw [blank] at w
          cases g <;> cases j <;> exact Kind.noConfusion w
        change ((r.inputAt z v).side j).2 = _ at eq
        rw [eq] at h
        exact l.1 h
      rw [eq]; exact l
    have m : ((r.inputAt z v).side j).2.kind = .germ := o.1
    rw [m]; simp [Kind.live]
  obtain ⟨x,there,near,eq,adj⟩ := Traverse.sender (j:=r) live
  have dist := close near
  have off (hue : (r.data x v).core.val.color = (r.data z v).core.val.color) : x ≠ Ten.shift z j r.M.B := fun e => by
    have := adj.mpr ⟨e,p.fits_ink r.n hue.symm⟩
    rw [apart] at this
    exact Bool.noConfusion this
  have liveX : (r.data x v).kind.live := eq ▸ live
  have outer (hue : (r.data x v).core.val.color = (r.data z v).core.val.color) : j = J := by
    by_contra ne
    have e : j = !J := by cases j <;> cases J <;> simp_all
    subst e
    exact (left x near there).elim (fun h => h hue) liveX.2
  by_cases solid : Seventeen.offer (Control.read (r.inputAt z v)) j ∨ ∃ g, extRequest (r.inputAt z v) j g
  · obtain ⟨x',a,b,c⟩ := solid_order r init early solid
    obtain rfl := Traverse.single (j:=r) a near read b there
    have hue : (r.data x' v).core.val.color = (r.data z v).core.val.color := by
      by_contra ne
      exact tame x' dist there ne c
    obtain rfl := outer hue
    obtain ⟨m,res⟩ := order_calls funds solid live
    rw [eq] at m res
    exact ⟨x',near,off hue,there,hue,.inl ⟨c,m,res⟩⟩
  obtain ⟨order,plain⟩ : gOrder (r.inputAt z v) j ∧ ∀ i, ¬hueMark (r.inputAt z v) i := by
    rcases cause with o|o|o
    · exact (solid (.inl o)).elim
    · exact (solid (.inr o)).elim
    exact o
  have germ : (r.data x v).kind = .germ := by
    have m : ((r.inputAt z v).side j).2.kind = .germ := order.1
    rwa [eq] at m
  have same {k : Bool} {x : ℤ} (near : Ten.nearSide r.M.B z k x) (eq : ((r.inputAt z v).side k).2 = r.data x v)
      (germ : (r.data x v).kind = .germ) : (r.data x v).core.val.color = (r.data z v).core.val.color := by
    have like : alike (r.inputAt z v) k := by
      by_contra no
      exact plain k (.inl ⟨by rw [eq]; exact germ,no⟩)
    unfold alike at like
    rw [eq,(germ_face init (early x (close near)) germ).1] at like
    exact like.symm
  have hue := same near eq germ
  obtain rfl := outer hue
  -- the able cell is on the same side
  obtain ⟨x₁,there₁,near₁,eq₁,_⟩ := Traverse.sender (j:=r) able.1
  rw [eq₁] at able
  have side : k = j := by
    by_contra ne
    have e : k = !j := by cases k <;> cases j <;> simp_all
    subst e
    rcases left x₁ near₁ there₁ with c|c
    · by_cases g : (r.data x₁ v).kind = .germ
      · exact c (same near₁ eq₁ g)
      exact tame x₁ (close near₁) there₁ c ⟨able.1,g⟩
    exact able.1.2 c
  subst side
  obtain rfl := Traverse.single (j:=r) near₁ near read there₁ there
  exact ⟨x₁,near,off hue,there,hue,.inr ⟨germ,able,plain⟩⟩

#print axioms front_loss'
#print axioms loss_read
#print axioms weak_loss
#print axioms sender_safe'
end
end Gacs.Paper.Frontier.Cradle.Splice
