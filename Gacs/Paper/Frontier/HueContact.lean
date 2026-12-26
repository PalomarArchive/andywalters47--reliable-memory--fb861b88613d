module

public import Gacs.Paper.Frontier.HueYoungEnd
public import Gacs.Paper.Frontier.HueSender
public import Gacs.Paper.Frontier.HueHome

/-! §§14.6, 14.8, 21.12. The loss of a cell at a front. On the inner side stand only cells of the other color, or dormant ones. Then the cell is
lost to a cell of its own color on the outer side, across a gap. This is a member or an arm which may still send, or a germ while no side of the
lost cell is marked. -/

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

/-- A member or a sending arm with its full time to live. -/
def Calls (x : ℤ) (v : Time) : Prop :=
  Kind.solid (r.data x v).kind ∧ ((r.data x v).kind = .member ∨ (r.data x v).core.val.age.val ≤ Gap15.stopAt r.s) ∧
    Control.reserve (r.data x v) 96

section call
variable {s : Level} {i : Ten.Input (Control.S s)}

theorem reserve_new {q : Control.D s} (live : q.kind.live) (well : q.death.dying = false)
    (room : (q.kind = .member ∧ q.core.val.doomed = false) ∨ q.core.val.age.val ≤ s.U-2*s.Q) : Control.reserve q 96 := by
  have h := stages s
  have big : 4*s.Q ≤ s.U := by unfold Level.U; omega
  refine ⟨live,?_,room.imp_right (fun r => by omega)⟩
  simp only [Fourteen.left,well,Bool.false_eq_true,ite_false,p₁,p₀]
  omega

/-- An order for a member, or for an arm. -/
theorem order_calls (f : Gap15.funded s) {j : Bool}
    (o : Seventeen.offer (Control.read i) j ∨ ∃ g, extRequest i j g) (live : (i.side j).2.kind.live) :
    ((i.side j).2.kind = .member ∨ (i.side j).2.core.val.age.val ≤ Gap15.stopAt s) ∧ Control.reserve (i.side j).2 96 := by
  rcases o with o|⟨g,o⟩
  · have g := o.1
    have m : (i.side j).2.kind = .member := g.1
    have well : (i.side j).2.death.dying = false := g.2.2.2.2.2.2.1
    have room : ¬((i.side j).2.core.val.doomed = true ∧ s.U-2*s.Q < (i.side j).2.core.val.age.val) := g.2.2.2.2.2.1
    refine ⟨.inl m,reserve_new live well ?_⟩
    by_cases q : (i.side j).2.core.val.doomed = true
    · exact .inr (le_of_not_gt fun h => room ⟨q,h⟩)
    exact .inl ⟨m,by simpa using q⟩
  have cap : (i.side j).2.core.val.age.val ≤ Gap15.stopAt s := by
    have t := o.2.1
    cases g
    · exact (show extension s (i.side j).2.core.val.age.val from t).2.trans f.retrieved
    exact t.2.1
  have well : (i.side j).2.death.dying = false := o.2.2.2.2.1.1
  refine ⟨.inr cap,reserve_new live well (.inr (cap.trans ?_))⟩
  unfold Gap15.stopAt Gap15.shrinkAges
  omega

end call

variable {r}

/-- A caller is still there after one upper dwell. -/
theorem Calls.stays (c : Calls r x v) (vu : v ≤ u) (lag : u < v+r.M.P.upper)
    (guard : ∀ q ≤ u, Fourteen.guard r.M r.h x q true) : r.present x u := by
  let P := fun (n : ℕ) (q : Control.D r.s) => (n = 0 ∧ Control.reserve q 96) ∨ (n = 1 ∧ q.kind.live) ∨ (2 ≤ n ∧ q.kind ≠ .vac)
  have near : 2*r.M.P.upper ≤ 3*r.M.P.lower := by exact_mod_cast (limits r.s).2.2.2.2
  obtain ⟨_,_,k,_⟩ : r.fundedAt x v u P := Stage.pay_calls P vu (fun q _ h => guard q h) (.inl ⟨rfl,c.2.2⟩)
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

/-- The loss of a front cell z at u, read at v. The outer side is J. -/
theorem front_loss (init : r.startBirth) (funds : Gap15.funded r.s) (late : 4*r.M.P.upper ≤ u) (vu : v < u) (lag : u < v+r.M.P.upper)
    (guard : ∀ y, |y-z| ≤ 5*(r.M.B:ℤ) → ∀ q ≤ u+5*r.M.P.upper, Fourteen.guard r.M r.h y q true)
    (read : r.present z v) (lat : (r.data z v).kind = .latent) (step : Follows (r.inputAt z v) (r.data z u)) (gone : ¬r.present z u)
    (flat : ∀ q, v ≤ q → q < u → r.data z q = r.data z v)
    (left : ∀ y, Ten.nearSide r.M.B z (!J) y → r.present y v →
      (r.data y v).core.val.color ≠ (r.data z v).core.val.color ∨ (r.data y v).kind = .latent)
    (tame : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → r.present y v → (r.data y v).core.val.color ≠ (r.data z v).core.val.color →
      ¬Kind.solid (r.data y v).kind) :
    ∃ x, Ten.nearSide r.M.B z J x ∧ x ≠ Ten.shift z J r.M.B ∧ r.present x v ∧
      (r.data x v).core.val.color = (r.data z v).core.val.color ∧
      (Calls r x v ∨ ((r.data x v).kind = .germ ∧ Control.able (r.data x v) J ∧ (∀ i, ¬hueMark (r.inputAt z v) i) ∧
        Traverse.encounter r x (!J) u (u+5*r.M.P.upper))) := by
  have width : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  have pos : 0 < r.M.P.upper := r.M.P.pos.trans_le r.M.P.ordered
  have vac : (r.data z u).kind = .vac := by
    by_contra h
    exact gone ((p.present _ _).mpr h)
  have vt : v ≤ u+5*r.M.P.upper := vu.le.trans le_self_add
  have early (y : ℤ) (hy : |y-z| ≤ 2*(r.M.B:ℤ)) (q : Time) (qv : q ≤ v) : Fourteen.guard r.M r.h y q true :=
    guard y (by omega) q (qv.trans vt)
  have close {k : Bool} {x : ℤ} (near : Ten.nearSide r.M.B z k x) : |x-z| ≤ 2*(r.M.B:ℤ) := by
    rw [abs_le]
    cases k <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega
  obtain ⟨dying,⟨k,_,able⟩,j,apart,cause⟩ := step.vacated lat vac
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
  refine ⟨x₁,near,off hue,there,hue,.inr ⟨germ,able,plain,?_⟩⟩
  refine refill r (z:=z) ?_ vu lag (fun y hy q hq => guard y ?_ q hq) (by simpa using able) ?_ ?_ ?_ ?_
  · exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) zero_le) late
  · have := abs_sub_le y x₁ z; omega
  · cases k <;> simp only [Ten.nearSide,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at near ⊢ <;> omega
  · intro e
    apply off hue
    cases k <;> simp only [Ten.shift,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega
  · intro q vq qu
    rcases le_total q v with l|l
    · refine retired_old r ?_ (fun y hy a av => guard y (by omega) a (av.trans vt)) read dying lat l
        (vq.le.trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _))
      have h := late
      rw [←NNReal.coe_le_coe] at h
      rw [←NNReal.coe_lt_coe] at vq lag pos ⊢
      push_cast at h vq lag pos ⊢
      linarith
    exact (p.present _ _).mpr (by
      change (r.data z q).kind ≠ .vac
      rw [flat q l qu,lat]; decide)
  · intro q vq qu
    rw [flat q vq qu]; exact lat

/-- A cell which just became solid is a member or an arm which may still send. -/
theorem fresh_solid (funds : Gap15.funded r.s) (late : 2*r.M.P.upper < w) (guard : ∀ q ≤ w, Fourteen.guard r.M r.h x q true)
    (aw : a < w) (on : ∀ q, a ≤ q → q ≤ w → r.present x q) (soft : ∀ q, a ≤ q → q < w → ¬Kind.solid (r.data x q).kind)
    (now : Kind.solid (r.data x w).kind) :
    switch r.h x w ∧ ((r.data x w).kind = .member ∨ (r.data x w).core.val.age.val ≤ Gap15.stopAt r.s) := by
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  obtain ⟨m,mw,sw,eq,last⟩ := Thirteen.latest reg.right reg.finite x w
  have am : a < m := by
    by_contra no
    refine soft a le_rfl aw ?_
    have same : r.h x a = r.h x w := by
      by_contra diff
      obtain ⟨c,ac,cw,ch⟩ := Thirteen.change_between reg.right aw.le (fun e => diff e.symm)
      exact (last c cw ch).not_gt ((not_lt.mp no).trans_lt ac)
    rwa [show r.data x a = r.data x w from congrArg (fun s => (r.cell s).2) same]
  have same : r.data x w = r.data x m := congrArg (fun s => (r.cell s).2) eq
  have mwe : m = w := by
    rcases mw.eq_or_lt with e|l
    · exact e
    exact (soft m am.le l (same ▸ now)).elim
  subst mwe
  refine ⟨sw,?_⟩
  by_cases mem : (r.data x m).kind = .member
  · exact .inl mem
  right
  obtain ⟨c,stamp,next,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt am) sw
  have flat (q : Time) (cq : c ≤ q) (qm : q < m) : r.h x q = r.h x c := Fourteen.throughout reg.right next cq qm
  have old : r.present x c ∧ ¬Kind.solid (r.data x c).kind := by
    let q := max a c
    have qm : q < m := max_lt am next.1
    have e := flat q (le_max_right _ _) qm
    have d : r.data x q = r.data x c := congrArg (fun s => (r.cell s).2) e
    refine ⟨?_,d ▸ soft q (le_max_left _ _) qm⟩
    change r.M.L.present (r.h x c)
    rw [←e]
    exact on q (le_max_left _ _) qm.le
  obtain ⟨q,_,_,_,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite stamp next old.1 (guard m le_rfl)
  have step := r.physical _ _ _ act
  have centre : r.data x q = r.data x c := congrArg (fun s => (r.cell s).2) seen
  have there : (r.data x q).kind ≠ .vac := by rw [centre]; exact (p.present _ _).mp old.1
  have off : ¬Kind.solid (r.data x q).kind := by rw [centre]; exact old.2
  have silent : (r.data x q).kind = .latent := by
    by_contra awake
    rcases (step.survivor ⟨there,awake⟩ now.1).2 with ⟨_,e⟩|⟨_,_,e⟩
    · have tag : (r.data x m).kind = (r.data x q).kind := by rw [step.kind,e]; rfl
      exact off (tag ▸ now)
    exact mem (by rw [step.kind,e]; rfl)
  obtain ⟨k,c',i,rule,_,_,_,_,child⟩ := step.nongerm silent now.1 now.2
  have zz : (r.data x m).kind = c' := congrArg (fun y : Cell r.s => y.kind) child
  obtain ⟨g,_,rec⟩ := rule.2.2.resolve_left (fun h => mem (zz.trans h.1))
  have cap := rec.cap funds
  have ag : (r.data x m).core.val.age = ((Control.front (r.inputAt x q)).side k).age := by
    have := congrArg (fun y : Cell r.s => y.age) child
    exact this
  rw [ag]
  rw [Bool.not_not] at cap
  exact cap

#print axioms Calls.stays
#print axioms front_loss
#print axioms fresh_solid
end
end Gacs.Paper.Frontier.Cradle.Splice
