module

public import Gacs.Paper.Frontier.HueCause
public import Gacs.Paper.Frontier.HueStay
public import Gacs.Paper.Frontier.TraverseYoung
public import Gacs.Paper.Time19.PressureMask

/-! §§14.6, 21.3, 21.12. The refill. A cell is cleared by a sender whose request is settled. The sender lives on and keeps its
request up as long as it sees nothing on that side, so within six upper dwells of the read a cell stands on that side again. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} (r : Stage p δ) {x z : ℤ} {v u t : Time} {j : Bool}

/-- An able cell lives on with its request up while its side toward the request is empty to the eye. -/
theorem issuer_holds (vt : v ≤ t) (short : t ≤ v+29*r.M.P.upper)
    (guard : ∀ q ≤ t, Fourteen.guard r.M r.h x q true) (able : Control.able (r.data x v) (!j))
    (away : ∀ q ≤ t, v < q+r.M.P.upper → r.present x q → (r.inputAt x q).adjacent j = false)
    (dark : ∀ q, v ≤ q → q ≤ t → r.present x q → ((r.inputAt x q).side j).2.kind = .vac) :
    (r.data x t).kind.live ∧ ((r.data x t).req j).on = true ∧
      (r.data x t).core.val.color = (r.data x v).core.val.color := by
  let P := fun (n : ℕ) (y : Control.D r.s) =>
    (Control.reserve y (96-n) ∧ y.core.val.color = (r.data x v).core.val.color) ∧ (y.req j).on = true
  have settle : settled ((r.data x v).req j) := by simpa using able.2.2.1
  obtain ⟨_,_,⟨a,b⟩,_⟩ : r.fundedAt x v t P := Stage.pay_calls_from P vt
    (fun q _ k => guard q k) ⟨⟨able.reserve,rfl⟩,settle.1⟩ (fun _ _ a => a.1.1.1.1) (by
      intro b ab bt _ y yb age _ step late n paid old
      have k : n+1 < 45 := Stage.budget45 (bt.trans short) (by push_cast; exact paid)
      have yt := yb.le.trans bt
      have on : r.present x y := (p.present r.n _).mpr old.1.1.1.1
      have off : (r.inputAt x y).adjacent j = false := away y yt (ab.trans age) on
      have still : ¬Seventeen.moves (Control.pulseRead (r.inputAt x y)) (r.data x y).depth := by
        apply Control.no_correction (j := j)
        intro ad
        rw [off] at ad
        exact Bool.noConfusion ad
      have price : Control.reserve (r.data x y) (96-(n+1)+1) := by
        rw [show 96-(n+1)+1 = 96-n from by omega]
        exact old.1.1
      have now := (step.spend price (by omega) (fun _ => still)).1
      refine ⟨⟨now,(step.live_hue old.1.1.1 now.1.1).trans old.1.2⟩,?_⟩
      have req := step.request price.1.1 now.1.1 j
      have up : ((r.inputAt x y).center.2.req j).on = true := old.2
      rw [req,off]
      rcases late with late|same
      case inr =>
        refine settled_stays _ _ _ ?_
        change settled ((r.data x y).req j)
        rw [same]
        exact settle
      rw [guarded_free _ _ (.inr (by simp [dark y late yt on])),requestStep,ite_eq_right (by simp),
        ite_eq_left (by simp [up])]
      simp [ordinaryRequest,up])
  exact ⟨a.1.1,b,a.2⟩

/-- Whatever a cell reads on a side stands on that side. -/
theorem side_real {q : Time} : ((r.inputAt x q).side j).2.kind = .vac ∨
    ∃ y, Ten.nearSide r.M.B x j y ∧ r.present y q ∧ (r.data y q).kind.live ∧
      ((r.inputAt x q).side j).2 = r.data y q := by
  rcases Time19.Chase.Pressure.actualSide r x q j with h|⟨y,near,live,eq⟩
  · left
    change ((r.inputAt x q).side j).2 = _ at h
    rw [h]; rfl
  exact .inr ⟨y,near,(p.present _ _).mpr live.1,live,eq⟩

/-- The refill. The lost cell z stood dormant and off the grid of x since one upper dwell before the read v, and it left at u. -/
theorem refill (late : 2*r.M.P.upper ≤ u) (vu : v < u) (lag : u < v+r.M.P.upper)
    (guard : ∀ y, |y-x| ≤ 3*(r.M.B:ℤ) → ∀ q ≤ u+5*r.M.P.upper, Fourteen.guard r.M r.h y q true)
    (able : Control.able (r.data x v) (!j))
    (side : Ten.nearSide r.M.B x j z) (off : z ≠ Ten.shift x j r.M.B)
    (stood : ∀ q, v < q+r.M.P.upper → q < u → r.present z q)
    (sleeps : ∀ q, v ≤ q → q < u → (r.data z q).kind = .latent) :
    Traverse.encounter r x j u (u+5*r.M.P.upper) := by
  have legal (q : Time) : Gacs.Paper.separated r.M.L.vacancy r.M.B (atTime r.h q) := r.ground.regular.legal q
  have same {y : ℤ} {q : Time} (near : Ten.nearSide r.M.B x j y) (on : r.present y q) (here : r.present x q)
      (zq : r.present z q) : y = z := by
    by_contra ne
    have a := legal q _ _ on zq
    have b := legal q _ _ zq on
    have c := legal q _ _ on here
    have d := legal q _ _ here on
    have e := legal q _ _ zq here
    have f := legal q _ _ here zq
    cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near side <;> omega
  by_contra no
  have none {y : ℤ} {q : Time} (uq : u ≤ q) (qt : q ≤ u+5*r.M.P.upper) (here : r.present x q)
      (near : Ten.nearSide r.M.B x j y) : ¬r.present y q := fun on => no ⟨q,⟨uq,qt⟩,here,y,near,on⟩
  have pos : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  have hold (q : Time) (uq : u ≤ q) (qt : q ≤ u+5*r.M.P.upper) :
      (r.data x q).kind.live ∧ ((r.data x q).req j).on = true ∧
        (r.data x q).core.val.color = (r.data x v).core.val.color := by
    refine issuer_holds r (vu.le.trans uq) ?_ (fun a h => guard x (by simp) a (h.trans qt)) able ?_ ?_
    · refine qt.trans ((add_le_add_left lag.le _).trans ?_)
      rw [←NNReal.coe_le_coe]; push_cast; linarith [NNReal.coe_nonneg r.M.P.upper]
    · intro a aq va here
      refine Bool.eq_false_iff.mpr fun ad => ?_
      obtain ⟨on,_⟩ := Stage.nearby ad
      have near : Ten.nearSide r.M.B x j (Ten.shift x j r.M.B) := Traverse.frontNear (j:=r) (by simpa using pos)
      rcases lt_or_ge a u with l|l
      · exact off (same near on here (stood a va l)).symm
      exact none l (aq.trans qt) here near on
    intro a va aq here
    refine (side_real r).resolve_right ?_
    rintro ⟨y,near,on,live,_⟩
    rcases lt_or_ge a u with l|l
    · have e := same near on here (stood a (va.trans_lt (lt_add_of_pos_right _ (r.M.P.pos.trans_le r.M.P.ordered))) l)
      rw [e] at live
      exact live.2 (sleeps a va l)
    exact none l (aq.trans qt) here near on
  refine no (Traverse.force late (fun y hy q hq => guard y hy q hq.2) le_rfl le_rfl
    (fun q lo hi => (p.present _ _).mpr (hold q lo hi).1.1) fun _ q lo hi => ?_)
  have h := hold q lo hi
  exact ⟨r.ground.letters _ h.1,h.2.1⟩

#print axioms issuer_holds
#print axioms refill
end
end Gacs.Paper.Frontier.Cradle.Splice
