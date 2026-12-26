module

public import Gacs.Paper.Frontier.HueYield
public import Gacs.Paper.Frontier.ReachYoung

/-! §§14.6, 14.8, 21.12. `weak_loss` with the sender: the cell across the gap is an arm or a member which may still send, or an able germ, and then the
lost cell carried no mark. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ} {r : Stage p δ} {x y z : ℤ} {a b u v w t : Time} {j J d : Bool}

/-- A cell with a reserve of two calls is still there after one upper dwell. -/
theorem reserve_stays' (c : Control.reserve (r.data x v) 47) (vu : v ≤ u) (lag : u < v+r.M.P.upper)
    (guard : ∀ q ≤ u, Fourteen.guard r.M r.h x q true) : r.present x u := by
  let P := fun (n : ℕ) (q : Control.D r.s) => (n = 0 ∧ Control.reserve q 47) ∨ (n = 1 ∧ q.kind.live) ∨ (2 ≤ n ∧ q.kind ≠ .vac)
  have near : 2*r.M.P.upper ≤ 3*r.M.P.lower := by exact_mod_cast (limits r.s).2.2.2.2
  obtain ⟨_,_,k,_⟩ : r.fundedAt x v u P := Stage.pay_calls P vu (fun q _ h => guard q h) (.inl ⟨rfl,c⟩)
    (fun n q h => by rcases h with h|h|h; exacts [h.2.1.1,h.2.1,h.2]) (by
      intro b _ bu _ q _ _ _ step n paid old
      rcases old with ⟨rfl,h⟩|⟨rfl,h⟩|⟨n2,_⟩
      · exact .inr (.inl ⟨rfl,step.covered_live (n:=46) h⟩)
      · exact .inr (.inr ⟨le_rfl,step.remains h⟩)
      exfalso
      have n2' : (2:ℝ) ≤ n := by exact_mod_cast n2
      have pos : (0:ℝ) < r.M.P.lower := by exact_mod_cast r.M.P.pos
      rw [←NNReal.coe_le_coe] at paid near bu
      rw [←NNReal.coe_lt_coe] at lag
      push_cast at paid near lag
      nlinarith)
  exact (p.present _ _).mpr (by rcases k with h|h|h; exacts [h.2.1.1,h.2.1,h.2])

/-- The loss of a front cell z at u, read at v. The outer side is J. -/
theorem gap_loss (init : r.startBirth) (funds : Gap15.funded r.s) (vu : v < u) (lag : u < v+r.M.P.upper)
    (guard : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → ∀ q ≤ u, Fourteen.guard r.M r.h y q true)
    (read : r.present z v) (lat : (r.data z v).kind = .latent) (step : Follows (r.inputAt z v) (r.data z u)) (gone : ¬r.present z u)
    (left : ∀ y, Ten.nearSide r.M.B z (!J) y → r.present y v →
      (r.data y v).core.val.color ≠ (r.data z v).core.val.color ∨ ∃ w, v ≤ w ∧ w ≤ u ∧ ¬r.present y w)
    (tame : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → r.present y v → (r.data y v).core.val.color ≠ (r.data z v).core.val.color →
      ¬Kind.solid (r.data y v).kind) :
    (r.data z v).death.dying = true ∧ ∃ x, Ten.nearSide r.M.B z J x ∧ x ≠ Ten.shift z J r.M.B ∧
      (r.data x v).core.val.color = (r.data z v).core.val.color ∧ (∀ q, v ≤ q → q ≤ u → r.present x q) ∧
      (Calls r x v ∨ ((r.data x v).kind = .germ ∧ Control.able (r.data x v) J ∧ ∀ i, ¬hueMark (r.inputAt z v) i)) := by
  have vac : (r.data z u).kind = .vac := by
    by_contra h
    exact gone ((p.present _ _).mpr h)
  have early (y : ℤ) (hy : |y-z| ≤ 2*(r.M.B:ℤ)) (q : Time) (qv : q ≤ v) : Fourteen.guard r.M r.h y q true :=
    guard y hy q (qv.trans vu.le)
  obtain ⟨dying,⟨k,_,able⟩,j,apart,cause⟩ := step.vacated lat vac
  refine ⟨dying,?_⟩
  have outer {k : Bool} {x : ℤ} (near : Ten.nearSide r.M.B z k x) (there : r.present x v)
      (hue : (r.data x v).core.val.color = (r.data z v).core.val.color) (res : Control.reserve (r.data x v) 47) :
      k = J ∧ ∀ q, v ≤ q → q ≤ u → r.present x q := by
    have stays (q : Time) (vq : v ≤ q) (qu : q ≤ u) : r.present x q :=
      reserve_stays' res vq (qu.trans_lt lag) (fun a aq => guard x (side_dist r near) a (aq.trans qu))
    refine ⟨?_,stays⟩
    by_contra ne
    have e : k = !J := by cases k <;> cases J <;> simp_all
    subst e
    rcases left x near there with h|⟨w,vw,wu,h⟩
    · exact h hue
    exact h (stays w vw wu)
  have off {k : Bool} {x : ℤ} (apart : (r.inputAt z v).adjacent k = false)
      (adj : (r.inputAt z v).adjacent k = true ↔ x = Ten.shift z k r.M.B ∧ r.M.L.fits (r.h z v) (r.h x v))
      (hue : (r.data x v).core.val.color = (r.data z v).core.val.color) : x ≠ Ten.shift z k r.M.B := fun e => by
    have := adj.mpr ⟨e,p.fits_ink r.n hue.symm⟩
    rw [apart] at this
    exact Bool.noConfusion this
  by_cases solid : Seventeen.offer (Control.read (r.inputAt z v)) j ∨ ∃ g, extRequest (r.inputAt z v) j g
  · obtain ⟨x,near,there,c⟩ := solid_order r init early solid
    have hue : (r.data x v).core.val.color = (r.data z v).core.val.color := by
      by_contra ne
      exact tame x (side_dist r near) there ne c
    have eq := eye r (early z (by simp) v le_rfl) read c.1 near
    obtain ⟨m,res⟩ := order_calls funds solid (eq ▸ c.1)
    rw [eq] at m res
    obtain ⟨x',there',near',eq',adj'⟩ := Traverse.sender (j:=r) (eq ▸ c.1 : ((r.inputAt z v).side j).2.kind.live)
    obtain rfl := Traverse.single (j:=r) near near' read there there'
    obtain ⟨rfl,stays⟩ := outer near there hue (res.weaken (by norm_num))
    exact ⟨x,near,off apart adj' hue,hue,stays,.inl ⟨c,m,res⟩⟩
  obtain ⟨order,plain⟩ : gOrder (r.inputAt z v) j ∧ ∀ i, ¬hueMark (r.inputAt z v) i := by
    rcases cause with o|o|o
    · exact (solid (.inl o)).elim
    · exact (solid (.inr o)).elim
    exact o
  have same {k : Bool} {x : ℤ} (near : Ten.nearSide r.M.B z k x) (eq : ((r.inputAt z v).side k).2 = r.data x v)
      (germ : (r.data x v).kind = .germ) : (r.data x v).core.val.color = (r.data z v).core.val.color := by
    have like : alike (r.inputAt z v) k := by
      by_contra no
      exact plain k (.inl ⟨by rw [eq]; exact germ,no⟩)
    unfold alike at like
    rw [eq,(germ_face init (early x (side_dist r near)) germ).1] at like
    exact like.symm
  -- the ordering germ
  have m : ((r.inputAt z v).side j).2.kind = .germ := order.1
  obtain ⟨x,there,near,eq,adj⟩ := Traverse.sender (j:=r) (by rw [m]; simp [Kind.live] : ((r.inputAt z v).side j).2.kind.live)
  have germ : (r.data x v).kind = .germ := by rwa [eq] at m
  have wish : ((r.inputAt z v).side j).2.repair.wish (!j) = .germ := order.2.1
  have calm : ((r.inputAt z v).side j).2.death.dying = false := order.2.2.1.1
  rw [eq] at wish calm
  have room := Reach.bidRoom init (early x (side_dist r near)) there germ wish
  have res : Control.reserve (r.data x v) 47 := by
    refine ⟨by rw [germ]; simp [Kind.live],?_,.inr (lt_of_le_of_lt (Nat.add_le_add_left (by norm_num) _) room)⟩
    simp only [Fourteen.left,calm,Bool.false_eq_true,ite_false,p₁,p₀]
    omega
  have hue := same near eq germ
  obtain ⟨rfl,_⟩ := outer near there hue res
  -- the able cell
  obtain ⟨x₁,there₁,near₁,eq₁,_⟩ := Traverse.sender (j:=r) able.1
  rw [eq₁] at able
  have hue₁ : (r.data x₁ v).core.val.color = (r.data z v).core.val.color := by
    by_cases g : (r.data x₁ v).kind = .germ
    · exact same near₁ eq₁ g
    by_contra ne
    exact tame x₁ (side_dist r near₁) there₁ ne ⟨able.1,g⟩
  obtain ⟨rfl,stays⟩ := outer near₁ there₁ hue₁ (able.reserve.weaken (by norm_num))
  obtain rfl := Traverse.single (j:=r) near₁ near read there₁ there
  exact ⟨x₁,near,off apart adj hue,hue,stays,.inr ⟨germ,able,plain⟩⟩

#print axioms gap_loss
end
end Gacs.Paper.Frontier.Cradle.Splice
