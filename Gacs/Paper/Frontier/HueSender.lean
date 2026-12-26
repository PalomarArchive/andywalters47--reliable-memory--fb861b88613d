module

public import Gacs.Paper.Frontier.HueSight

/-! §§14.6, 21.12. The sender is safe. A germ x which cleared a cell on its side j meets a cell there within five upper dwells. If only
cells of the other color come there, x is marked in time and is not lost to a germ. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} (r : Stage p δ) {x : ℤ} {a u v w t : Time} {j k : Bool}

/-- An able germ stays a germ for 29 upper dwells. -/
theorem germ_stays (vt : v ≤ t) (short : t ≤ v+29*r.M.P.upper)
    (guard : ∀ q ≤ t, Fourteen.guard r.M r.h x q true) (able : Control.able (r.data x v) k)
    (germ : (r.data x v).kind = .germ) : (r.data x t).kind = .germ := by
  obtain ⟨_,_,k,_⟩ := Stage.pay_calls (fun n (y : Control.D r.s) => Control.reserve y (96-n) ∧ y.kind = .germ) vt
    (fun q _ h => guard q h) ⟨able.reserve,germ⟩ (fun _ _ h => h.1.1.1) (by
      intro b _ bt _ y yb _ _ step n paid old
      have k : n+1 < 45 := Stage.budget45 (bt.trans short) (by push_cast; exact paid)
      have price : Control.reserve (r.data x y) (96-(n+1)+1) := by
        rw [show 96-(n+1)+1 = 96-n from by omega]
        exact old.1
      have now := step.spend price (by omega) (fun m => (Kind.noConfusion (m.symm.trans old.2)))
      exact ⟨now.1,now.2.trans old.2⟩)
  exact k.2

/-- A trusted cell stays trusted while it stands and is never an arm or a member. -/
theorem trust_run (av : a ≤ v) (guard : ∀ q ≤ v, Fourteen.guard r.M r.h x q true) (old : Trusts (r.data x a))
    (on : ∀ q, a ≤ q → q ≤ v → r.present x q) (soft : ∀ q, a ≤ q → q ≤ v → ¬Kind.solid (r.data x q).kind) :
    Trusts (r.data x v) := by
  obtain ⟨_,_,k,_⟩ := Stage.pay_calls (fun _ (y : Control.D r.s) => Trusts y) av (fun q _ h => guard q h) old
    (fun _ _ h => trusts_there h) (fun b ab bv _ _ _ _ _ step _ _ now =>
      trusts_call step now ((p.present _ _).mp (on b ab.le bv)) (soft b ab.le bv))
  exact k

/-- On side j of x stand only cells of the other color. -/
def Facing (r : Stage p δ) (x : ℤ) (j : Bool) (q : Time) : Prop :=
  ∀ y, Ten.nearSide r.M.B x j y → r.present y q → (r.data x q).core.val.color ≠ (r.data y q).core.val.color

/-- A germ that a facing cell reads on that side has the other color. -/
theorem facing_mark (init : r.startBirth) {q : Time} (guard : ∀ z, |z-x| ≤ 2*(r.M.B:ℤ) → ∀ a ≤ q, Fourteen.guard r.M r.h z a true)
    (face : Facing r x j q) (germ : ((r.inputAt x q).side j).2.kind = .germ) : ¬alike (r.inputAt x q) j := by
  intro like
  rcases side_real r (x:=x) (j:=j) (q:=q) with h|⟨y,near,on,_,eq⟩
  · exact Kind.noConfusion (h.symm.trans germ)
  rw [eq] at germ
  have dist : |y-x| ≤ 2*(r.M.B:ℤ) := by
    rw [abs_le]
    cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega
  apply face y near on
  unfold alike at like
  rw [eq,(germ_face init (guard y dist) germ).1] at like
  exact like

/-- A mark on a facing side is still there at the read of a loss. -/
theorem held_mark (init : r.startBirth) (av : a ≤ v)
    (guard : ∀ z, |z-x| ≤ 2*(r.M.B:ℤ) → ∀ q ≤ v, Fourteen.guard r.M r.h z q true)
    (old : Trusts (r.data x a)) (held : hueHeld (r.data x a) j)
    (on : ∀ q, a ≤ q → q ≤ v → r.present x q) (soft : ∀ q, a ≤ q → q ≤ v → ¬Kind.solid (r.data x q).kind)
    (face : ∀ q ≤ v, a < q+r.M.P.upper → (switch r.h x a → a < q) → Facing r x j q) (here : Facing r x j v) : hueMark (r.inputAt x v) j := by
  have side (q : Time) (qv : q ≤ v) (near : a < q+r.M.P.upper) (new : switch r.h x a → a < q)
      (germ : ((r.inputAt x q).side j).2.kind = .germ) :=
    facing_mark r init (fun z hz b bq => guard z hz b (bq.trans qv)) (face q qv near new) germ
  obtain ⟨t,h⟩ := mark_run r av (guard x (by simp)) old held on soft (fun q qv near new _ germ => side q qv near new germ)
  refine mark_read t h fun germ => ?_
  rcases av.eq_or_lt with e|l
  · subst e
    exact facing_mark r init guard here germ
  exact side v le_rfl (av.trans_lt (lt_add_of_pos_right _ (r.M.P.pos.trans_le r.M.P.ordered))) (fun _ => l) germ

/-- F3. The sender of a loss is not lost to a germ while it faces the other color. -/
theorem sender_safe (init : r.startBirth) (late : 2*r.M.P.upper < u) (vu : v < u) (lag : u < v+r.M.P.upper) (vw : v ≤ w)
    (guard : ∀ z, |z-x| ≤ 6*(r.M.B:ℤ) → ∀ q ≤ w, Fourteen.guard r.M r.h z q true)
    (able : Control.able (r.data x v) k) (germ : (r.data x v).kind = .germ)
    (empty : ∀ y, Ten.nearSide r.M.B x j y → ¬r.present y u)
    (again : Traverse.encounter r x j u (u+5*r.M.P.upper))
    (on : ∀ q, v ≤ q → q ≤ w → r.present x q) (soft : ∀ q, v ≤ q → q ≤ w → ¬Kind.solid (r.data x q).kind)
    (face : ∀ q, u ≤ q → q ≤ w → Facing r x j q)
    (lat : (r.data x w).kind = .latent) : hueMark (r.inputAt x w) j := by
  have H0 : (0:ℝ) ≤ (r.M.P.upper:ℝ) := NNReal.coe_nonneg _
  have site (q : Time) (qw : q ≤ w) := guard x (by simp) q qw
  -- the sender is a germ for 29 dwells, so the loss is later
  have far : v+29*r.M.P.upper < w := by
    by_contra no
    have g := germ_stays r vw (not_lt.mp no) site able germ
    exact Kind.noConfusion (g.symm.trans lat)
  obtain ⟨m,⟨um,mt⟩,_,y,near,there⟩ := again
  obtain ⟨b,ub,bm,born,_,_⟩ := last_birth r.ground.regular um (empty y near) there
  have dist : |y-x| ≤ 2*(r.M.B:ℤ) := by
    rw [abs_le]
    cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega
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
  have vs : v ≤ s := (vu.trans ub).le.trans le_self_add
  have grown (q : Time) (lo : s ≤ q) (hi : q ≤ s+3*r.M.P.upper) : (r.data y q).kind = .germ := by
    refine newborn_germ r (late.trans ub) (fun z hz a aq => guard z ?_ a ((aq.trans hi).trans inside)) born lo ?_
    · have := abs_sub_le z y x; omega
    refine (hi.trans se.le).trans (add_le_add_right (mul_le_mul_of_nonneg_right (by norm_num) zero_le) _)
  have own (q : Time) (lo : s ≤ q) (hi : q ≤ s+3*r.M.P.upper) : (r.data x q).kind = .germ :=
    germ_stays r (vs.trans lo) (hi.trans ends) (fun a aq => site a ((aq.trans hi).trans inside)) able germ
  have us : u ≤ s := ub.le.trans le_self_add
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

#print axioms germ_stays
#print axioms held_mark
#print axioms sender_safe
end
end Gacs.Paper.Frontier.Cradle.Splice
