module

public import Gacs.Paper.Frontier.HueLost
public import Gacs.Paper.Frontier.HueRefill
public import Gacs.Paper.Frontier.TraverseBehind

/-! §§14.6, 14.16, 21.12. The two ways to lose a cell. Either an arm or a member was in sight, or the sender was a germ of the same
color off the grid of the lost cell, no side of the lost cell was marked, and a cell stands beside the sender again within five
upper dwells. -/

@[expose] public section

namespace Gacs.Paper.Frontier.Cradle.Splice
open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen Gap15 Seventeen Seventeen.Locus
open scoped Classical ENNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open SelfOrg Control FirstHue
open scoped Control
variable {p : Design} {δ : ℝ}

/-- `first_leave`, and the cell does not change between the read and the loss. -/
theorem first_loss (r : Stage p δ) {z : ℤ} {a t : Time} (at' : a ≤ t)
    (guard : ∀ v ≤ t, Fourteen.guard r.M r.h z v true)
    (on : r.present z a) (off : ¬r.present z t) :
    ∃ u, a < u ∧ u ≤ t ∧ (∀ v, a ≤ v → v < u → r.present z v) ∧ ¬r.present z u ∧
      ∃ v < u, u < v+r.M.P.upper ∧ r.present z v ∧ (r.data z v).kind = .latent ∧
        Follows (r.inputAt z v) (r.data z u) ∧ ∀ q, v ≤ q → q < u → r.data z q = r.data z v := by
  have reg : Regular r.M.L.vacancy r.M.B r.h := r.ground.regular
  obtain ⟨y,hy,u,au,ut,gone,least⟩ := first_bad reg.right (Set.finite_singleton z)
    (fun _ s => ¬r.M.L.present s) rfl at' (by rintro _ rfl k; exact k on) off
  obtain rfl : y = z := hy
  have before : ∀ v, a ≤ v → v < u → r.present y v :=
    fun v av vu => not_not.mp (least _ rfl v av vu)
  refine ⟨u,au,ut,before,gone,?_⟩
  obtain ⟨b,bu,tick,_,last⟩ := Thirteen.latest reg.right reg.finite y u
  have now : b = u := by
    refine le_antisymm bu (not_lt.mp fun lt => ?_)
    have diff : r.h y u ≠ r.h y (max a b) := fun e => gone (by
      rw [e]
      exact before _ (le_max_left _ _) (max_lt au lt))
    obtain ⟨w,low,high,sw⟩ := Thirteen.change_between reg.right (max_lt au lt).le diff
    exact (last w high sw).not_gt ((le_max_right _ _).trans_lt low)
  subst now
  obtain ⟨q,sq,next,_⟩ := Thirteen.prior reg.finite (zero_le.trans_lt au) tick
  have held : r.present y q := by
    have flat : r.h y (max a q) = r.h y q := by
      by_contra diff
      obtain ⟨w,low,high,sw⟩ := Thirteen.change_between reg.right (le_max_right a q) diff
      exact (next.2.2 w low sw).not_gt (high.trans_lt (max_lt au next.1))
    change r.M.L.present (r.h y q)
    rw [←flat]
    exact before _ (le_max_left _ _) (max_lt au next.1)
  obtain ⟨v,qv,lag,near,seen,act⟩ := Fourteen.observation r.ok.2 reg.right reg.finite
    sq next held (guard b ut)
  have pos := r.M.P.pos
  have vb : v < b := (lt_add_of_pos_right _ (by positivity : 0 < r.M.P.lower/4)).trans_le lag
  have read : r.present y v := by
    change r.M.L.present (r.h y v)
    rw [show r.h y v = r.h y q from seen]
    exact held
  have step := r.physical _ _ _ act
  refine ⟨v,vb,near,read,not_not.mp fun awake => gone (live_stays r step read awake),step,fun w vw wb => ?_⟩
  exact congrArg (fun s => (r.cell s).2) ((Fourteen.throughout reg.right next (qv.le.trans vw) wb).trans seen.symm)

/-- A dormant cell which was retired has stood for more than 28 upper dwells. -/
theorem retired_old (r : Stage p δ) {z : ℤ} {q v : Time} (late : 2*r.M.P.upper < q)
    (guard : ∀ y, |y-z| ≤ 3*(r.M.B:ℤ) → ∀ a ≤ v, Fourteen.guard r.M r.h y a true)
    (on : r.present z v) (dying : (r.data z v).death.dying = true) (lat : (r.data z v).kind = .latent)
    (qv : q ≤ v) (short : v ≤ q+29*r.M.P.upper) : r.present z q := by
  by_contra off
  obtain ⟨b,qb,bv,born,sw,_⟩ := last_birth r.ground.regular qv off on
  have pos : 0 < r.M.P.upper := r.M.P.pos.trans_le r.M.P.ordered
  have one : r.M.P.upper ≤ 2*r.M.P.upper := le_mul_of_one_le_left zero_le (by norm_num)
  have fresh : Control.firstRead (r.data z b) :=
    Stage.initialized (Stage.late_valid (one.trans_lt (late.trans qb)) (guard z (by simp) b bv) born) born
  have split : q-r.M.P.upper+r.M.P.upper = q := tsub_add_cancel_of_le (one.trans late.le)
  have low : r.M.P.upper < q-r.M.P.upper := by
    rw [lt_tsub_iff_right,←two_mul]; exact late
  obtain ⟨n,_,o,_⟩ := Traverse.reserve (j:=r) (t:=v) sw low (split.le.trans qb.le)
    (fun y hy a ha => guard y hy a ha.2) fresh bv (short.trans (add_le_add_left qb.le _))
  rcases o with ⟨_,f⟩|⟨_,g⟩
  · exact Bool.noConfusion (f.2.1.symm.trans dying)
  exact Kind.noConfusion (g.symm.trans lat)

/-- What a cell loses its place to. -/
inductive Loss (r : Stage p δ) (z : ℤ) (v u : Time) : Prop where
  | solid (x : ℤ) (j : Bool) (side : Ten.nearSide r.M.B z j x) (there : r.present x v) (kind : Kind.solid (r.data x v).kind)
  | germ (x : ℤ) (j : Bool) (side : Ten.nearSide r.M.B z j x) (there : r.present x v) (kind : (r.data x v).kind = .germ)
      (off : x ≠ Ten.shift z j r.M.B) (hue : (r.data x v).core.val.color = (r.data z v).core.val.color)
      (able : Control.able (r.data x v) j) (plain : ∀ i, ¬hueMark (r.inputAt z v) i)
      (again : Traverse.encounter r x (!j) u (u+5*r.M.P.upper))

/-- A solid order is given by a solid. -/
theorem solid_order (r : Stage p δ) (init : r.startBirth) {z : ℤ} {v : Time} {j : Bool}
    (guard : ∀ y, |y-z| ≤ 2*(r.M.B:ℤ) → ∀ a ≤ v, Fourteen.guard r.M r.h y a true)
    (order : Seventeen.offer (Control.read (r.inputAt z v)) j ∨ ∃ g, extRequest (r.inputAt z v) j g) :
    ∃ x, Ten.nearSide r.M.B z j x ∧ r.present x v ∧ Kind.solid (r.data x v).kind := by
  have width : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  rcases Time19.Chase.Pressure.actualSide r z v j with blank|⟨x,near,live,eq⟩
  · change ((r.inputAt z v).side j).2 = _ at blank
    exfalso
    rcases order with o|⟨g,o⟩
    · have m : ((r.inputAt z v).side j).2.kind = .member := o.1.1
      rw [blank] at m
      exact Kind.noConfusion m
    have w := request_order o
    rw [blank] at w
    cases g <;> cases j <;> exact Kind.noConfusion w
  change ((r.inputAt z v).side j).2 = _ at eq
  refine ⟨x,near,(p.present _ _).mpr live.1,live,fun germ => ?_⟩
  rcases order with o|⟨g,o⟩
  · have m : ((r.inputAt z v).side j).2.kind = .member := o.1.1
    rw [eq,germ] at m
    exact Kind.noConfusion m
  have w := request_order o
  rw [eq] at w
  have dist : |x-z| ≤ 2*(r.M.B:ℤ) := by
    rw [abs_le]
    cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega
  have f := (germ_face init (guard x dist) germ).2 (!j)
  change (r.data x v).repair.wish (!j) = _ ∨ (r.data x v).repair.wish (!j) = _ at f
  rw [w] at f
  cases g <;> cases j <;> exact f.elim (fun h => Kind.noConfusion h) (fun h => Kind.noConfusion h)

/-- Every lost cell is lost in one of the two ways. -/
theorem loss (r : Stage p δ) (init : r.startBirth) {z : ℤ} {a t : Time} (at' : a ≤ t) (late : 4*r.M.P.upper ≤ a)
    (guard : ∀ y, |y-z| ≤ 5*(r.M.B:ℤ) → ∀ q ≤ t+5*r.M.P.upper, Fourteen.guard r.M r.h y q true)
    (on : r.present z a) (off : ¬r.present z t) :
    ∃ u v, a < u ∧ u ≤ t ∧ (∀ q, a ≤ q → q < u → r.present z q) ∧ ¬r.present z u ∧ v < u ∧ u < v+r.M.P.upper ∧
      r.present z v ∧ (r.data z v).kind = .latent ∧ Loss r z v u := by
  have width : (0:ℤ) < r.M.B := by exact_mod_cast r.M.width
  have pos : 0 < r.M.P.upper := r.M.P.pos.trans_le r.M.P.ordered
  obtain ⟨u,au,ut,before,gone,v,vu,lag,read,lat,step,flat⟩ :=
    first_loss r at' (fun q qt => guard z (by simp) q (qt.trans le_self_add)) on off
  refine ⟨u,v,au,ut,before,gone,vu,lag,read,lat,?_⟩
  have vac : (r.data z u).kind = .vac := by
    by_contra h
    exact gone ((p.present _ _).mpr h)
  obtain ⟨dying,⟨j,apart,able⟩,k,cause⟩ := step.vacated lat vac
  have vt : v ≤ t+5*r.M.P.upper := (vu.le.trans ut).trans le_self_add
  have early (y : ℤ) (hy : |y-z| ≤ 2*(r.M.B:ℤ)) (q : Time) (qv : q ≤ v) : Fourteen.guard r.M r.h y q true :=
    guard y (by omega) q (qv.trans vt)
  obtain ⟨x,there,near,eq,adj⟩ := Traverse.sender (j:=r) able.1
  rw [eq] at able
  have dist : |x-z| ≤ 2*(r.M.B:ℤ) := by
    rw [abs_le]
    cases j <;> simp only [Ten.nearSide,Bool.false_eq_true,ite_false,ite_true] at near <;> omega
  by_cases germ : (r.data x v).kind = .germ
  swap
  · exact .solid x j near there ⟨able.1,germ⟩
  rcases cause with ⟨_,o|o|⟨_,plain⟩⟩
  · obtain ⟨y,a,b,c⟩ := solid_order r init early (.inl o)
    exact .solid y k a b c
  · obtain ⟨y,a,b,c⟩ := solid_order r init early (.inr o)
    exact .solid y k a b c
  have like : alike (r.inputAt z v) j := by
    by_contra no
    exact plain j (.inl ⟨by rw [eq]; exact germ,no⟩)
  have hue : (r.data x v).core.val.color = (r.data z v).core.val.color := by
    unfold alike at like
    rw [eq,(germ_face init (early x dist) germ).1] at like
    exact like.symm
  have apartBy : x ≠ Ten.shift z j r.M.B := fun e => by
    have := adj.mpr ⟨e,p.fits_ink r.n hue.symm⟩
    rw [apart] at this
    exact Bool.noConfusion this
  refine .germ x j near there germ apartBy hue able plain ?_
  have five : v ≤ v+29*r.M.P.upper := le_self_add
  refine refill r (z:=z) ?_ vu lag (fun y hy q hq => guard y ?_ q (hq.trans (add_le_add_left ut _))) (by simpa using able) ?_ ?_ ?_ ?_
  · refine le_trans ?_ (late.trans au.le)
    exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
  · have := abs_sub_le y x z; omega
  · cases j <;> simp only [Ten.nearSide,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at near ⊢ <;> omega
  · intro e
    apply apartBy
    cases j <;> simp only [Ten.shift,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega
  · intro q vq qu
    rcases le_total q v with l|l
    · refine retired_old r ?_ (fun y hy a av => guard y (by omega) a (av.trans vt)) read dying lat l
        (vq.le.trans (add_le_add_right (le_mul_of_one_le_left zero_le (by norm_num)) _))
      have h := late.trans au.le
      rw [←NNReal.coe_le_coe] at h
      rw [←NNReal.coe_lt_coe] at vq lag pos ⊢
      push_cast at h vq lag pos ⊢
      linarith
    exact (p.present _ _).mpr (by
      change (r.data z q).kind ≠ .vac
      rw [flat q l qu,lat]; decide)
  · intro q vq qu
    rw [flat q vq qu]; exact lat

#print axioms retired_old
#print axioms loss
end
end Gacs.Paper.Frontier.Cradle.Splice
