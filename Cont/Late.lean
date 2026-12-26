module

public import Cont.Calls

/-! Late orders at one pitch. A member under an order to retire at an age above U-2Q was under it one call before. So an
order which ends in a retirement is at least 2Q-2 calls old. The first two lemmas are taken from the relight thread and
the counting follows the team's `short_order`. -/

@[expose] public section

namespace Gacs.Paper.SteadyBirth
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open Gacs.Paper.Frontier Gacs.Paper.Frontier.Stage Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {a b t u w : Time} {n : ℕ}

theorem near_age {s : Level} {x y : Age s} (h : |offset x y| ≤ 1) :
    y.val = x.val ∨ y.val = x.val+1 ∨ x.val = y.val+1 ∨ (x.val+1 = s.U ∧ y.val = 0) ∨
      (x.val = 0 ∧ y.val+1 = s.U) := by
  have hx := x.isLt
  have hy := y.isLt
  have big := long_age s
  have eq : ((x.val:ℤ)+offset x y : ZMod s.U) = ((y.val:ℤ) : ZMod s.U) := by
    unfold Fourteen.offset Eight.amod
    simp
  have eq' : (((x.val:ℤ)+offset x y : ℤ) : ZMod s.U) = ((y.val:ℤ) : ZMod s.U) := by
    push_cast at eq ⊢
    exact eq
  obtain ⟨c,hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq'
  rw [abs_le] at h
  have c₁ : c < 2 := by
    by_contra! no
    nlinarith
  have c₂ : -2 < c := by
    by_contra! no
    nlinarith
  have : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases this with rfl|rfl|rfl <;> omega

open Control in
theorem doom_back {i : Ten.Input (Control.S j.s)} {z : Control.D j.s} (f : Control.Follows i z)
    (m : i.center.2.kind = .member) (m' : z.kind = .member) (doom : z.core.val.doomed = true)
    (high : j.s.U-2*j.s.Q < z.core.val.age.val) :
    (Control.cells i).center.doomed = true ∧
      j.s.U-2*j.s.Q ≤ (Control.cells i).center.age.val := by
  have live : i.center.2.kind.live := by rw [m]; trivial
  have next : z.kind.live := by rw [m']; trivial
  have eq := f.head next.1
  have near₀ := near_age (j.unit_on f m m')
  change z.core.val.age.val = (Control.cells i).center.age.val ∨
    z.core.val.age.val = (Control.cells i).center.age.val+1 ∨
    (Control.cells i).center.age.val = z.core.val.age.val+1 ∨
    ((Control.cells i).center.age.val+1 = j.s.U ∧ z.core.val.age.val = 0) ∨
    ((Control.cells i).center.age.val = 0 ∧ z.core.val.age.val+1 = j.s.U) at near₀
  have st := stages j.s
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  rcases (f.survivor live next).2 with ⟨_,e⟩|⟨_,_,e⟩
  · rw [e] at eq
    have dd : z.core.val.doomed =
        if Control.decision i then i.center.2.result.doomed else Control.headDoom i :=
      congrArg Head.doomed eq
    by_cases zero : (Control.cells i).center.age.val = 0
    · exfalso
      have no : ¬Control.decision i := fun h => by
        have := h.1
        omega
      rw [ite_eq_right no,Control.headDoom_zero i m zero] at dd
      exact Bool.noConfusion (dd.symm.trans doom)
    have old : j.s.U-2*j.s.Q ≤ (Control.cells i).center.age.val := by omega
    have no : ¬Control.decision i := fun h => by
      have := h.1
      omega
    rw [ite_eq_right no] at dd
    exact ⟨(Control.end_retained i (by omega)).symm.trans (Control.headDoom_true i (dd.symm.trans doom)),old⟩
  rw [e] at eq
  have : z.core.val.age.val = 0 := congrArg (fun h => h.age.val) eq
  omega

/-- A member under an order to retire, above age U-2Q. -/
def lateOrder (j : Stage p d) (x : ℤ) (t : Time) : Prop :=
  member j.A x t ∧ (j.A.F (j.A.h x t)).doomed = true ∧ j.s.U-2*j.s.Q < (j.A.F (j.A.h x t)).age.val

/-- A newborn has the order and the age of its donor, which gives nothing under a late order. -/
theorem born_unforged {x : ℤ} {dir : Bool} {u : Time} (f : funded j.s) (h : Ingress j.A x u t dir)
    (m : member j.A x t) : ¬lateOrder j x t := by
  have give := (h.issued m (j.protocol f).heal).2.2.1.2.2.2.2.2.1
  have site := donorSite h
  obtain ⟨caller,ex⟩ : ∃ caller, explains (Gap15.seen j.A x u) (atCell j.A ⟨x,t⟩) caller dir := by
    rcases h.2.1 with ⟨_,g⟩|⟨_,g⟩ <;> exact ⟨_,g⟩
  have eq := ex.2.2.2.2
  have pos : (Gap15.seen j.A x u).side dir = j.A.F (j.A.h (near j.A x dir) u) := congrArg j.A.F site
  have dd₀ := congrArg (fun c : Cell j.s => c.toHead.doomed) eq
  have dd : (j.A.F (j.h x t)).doomed = true → ((Gap15.seen j.A x u).side dir).doomed = true :=
    fun h => Fourteen.animate_marked _ _ (dd₀.symm.trans h)
  have aa₀ := congrArg (fun c : Cell j.s => c.toHead.age.val) eq
  have aa : (j.A.F (j.h x t)).age.val = ((Gap15.seen j.A x u).side dir).age.val := aa₀
  rw [pos] at dd aa
  rintro ⟨_,p,q⟩
  exact give ⟨dd p,aa ▸ q⟩

/-- A late order starts at age at most U-2Q+1. -/
theorem starts_late (f : funded j.s) (call : producedAt j.A x u w)
    (held : holdsUntil j.A x u w) (old : ¬lateOrder j x u) (new : lateOrder j x w) :
    (j.A.F (j.A.h x w)).age.val ≤ j.s.U-2*j.s.Q+1 := by
  have now : (j.data x w).kind = .member := new.1
  have after : (j.data x w).kind.live := by rw [now];trivial
  have follow := j.physical (atTime j.h u) x _ call
  by_cases live : (j.inputAt x u).center.2.kind.live
  · have before : (j.inputAt x u).center.2.kind = .member := by
      obtain ⟨_,step⟩ := follow.survivor live after
      have h := follow.head after.1
      rcases step with ⟨_,e⟩ | ⟨_,_,e⟩
      · rw [e] at h
        exact (congrArg Head.kind h).symm.trans now
      rw [e] at h
      have : (j.data x w).core.val.age.val = 0 := congrArg (fun h => h.age.val) h
      have hi : j.s.U-2*j.s.Q < (j.data x w).core.val.age.val := new.2.2
      omega
    have prev := doom_back (j:=j) follow before now new.2.1 new.2.2
    change (j.A.F (j.h x u)).doomed = true ∧ j.s.U-2*j.s.Q ≤ (j.A.F (j.h x u)).age.val at prev
    have eq : (j.A.F (j.h x u)).age.val = j.s.U-2*j.s.Q :=
      le_antisymm (not_lt.mp fun h => old ⟨before,prev.1,h⟩) prev.2
    have near := near_age (j.unit_on follow before now)
    have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
    have q := (stages j.s).1
    change (j.A.F (j.h x w)).age.val = (j.A.F (j.h x u)).age.val ∨
      (j.A.F (j.h x w)).age.val = (j.A.F (j.h x u)).age.val+1 ∨
      (j.A.F (j.h x u)).age.val = (j.A.F (j.h x w)).age.val+1 ∨
      ((j.A.F (j.h x u)).age.val+1 = j.s.U ∧ (j.A.F (j.h x w)).age.val = 0) ∨
      ((j.A.F (j.h x u)).age.val = 0 ∧ (j.A.F (j.h x w)).age.val+1 = j.s.U) at near
    change (j.A.F (j.h x w)).age.val ≤ _
    omega
  rcases (j.table f).inward call held live after (.inr now) with ⟨miss,_⟩ | ⟨dir,born⟩
  · exact absurd miss (now.trans_ne (by decide))
  exact (born_unforged f born new.1 new).elim

/-- **After a date without a late order there is no retirement for fewer than Q-2 upper dwells.** -/
theorem no_order (f : funded j.s) {L : ℕ} (width : L+2 < j.s.Q)
    (checks : ∀ v, a < v → v ≤ t → Fifteen.tested j.A ⟨x,v⟩ ∧ Fourteen.guard j.M j.h x v true)
    (l : a ≤ t) (len : t ≤ a+(L:Time)*j.s.high) (atA : ¬lateOrder j x a) :
    ¬(lateOrder j x t ∧ (j.A.F (j.A.h x t)).age.val = j.s.U-1) := by
  rintro ⟨liveT,last⟩
  have shape : j.s.U = j.s.stop+4*j.s.Q := rfl
  let P := fun y => (j.A.F y).kind = .member ∧ (j.A.F y).doomed = true ∧ j.s.U-2*j.s.Q < (j.A.F y).age.val
  have reg := j.ground.regular
  obtain ⟨r,ra,sw,eqr,top⟩ := latest reg.right reg.finite x a
  have off : ¬P (j.h x r) := fun h => atA (by unfold lateOrder member; rw [eqr]; exact h)
  obtain ⟨i,b,ri,si,ib,bt,miss,on⟩ := enters reg.right reg.finite P sw (ra.trans l) off liveT
  have ab : a < b := by
    by_contra! ba
    exact (ri.trans_lt ib.1).not_ge (top b ba ib.2.1)
  have check := checks b ab bt
  have live := on b ⟨le_rfl,bt⟩
  have old : j.M.L.present (j.h x i) := by
    have here : (atCell j.A ⟨x,b⟩).kind.live := by
      change (j.A.F (j.A.h x b)).kind.live
      rw [live.1]; trivial
    rcases prior_live j.A j.ground check.1 here with ⟨z,_⟩|⟨_,e,pres⟩
    · exact ((zero_le.trans_lt ab).ne' z).elim
    have left : leftValue j.h x b (j.h x i) :=
      ⟨i,ib.1,fun _ l k => throughout reg.right ib l.le k⟩
    rwa [left_unique left e]
  obtain ⟨u,iu,lag,_,eq,act⟩ := Fourteen.observation j.ground.tests reg.right reg.finite si ib old check.2
  have held : holdsUntil j.A x u b := fun _ l =>
    (throughout reg.right ib (iu.le.trans l.1) l.2).trans eq.symm
  have first := starts_late f (u:=u) (w:=b) (x:=x) act held
    (show ¬P (j.A.h x u) from by rwa [eq]) live
  have cap : j.fundedAt x b t (fun n z => z.kind = .member ∧ j.s.U-2*j.s.Q < z.repair.age.val ∧
        z.repair.age.val ≤ j.s.U-2*j.s.Q+1+n) := by
    refine pay_calls _ bt (fun v h k => (checks v (ab.trans h) k).2)
      ⟨live.1,live.2.2,first⟩ (fun _ _ h => h.1.trans_ne (by decide)) ?_
    rintro y by' yt _ c _ _ _ follow n _ ⟨m,hi,cap⟩
    have now := on y ⟨by'.le,yt⟩
    have mem : (j.data x y).kind = .member := now.1
    refine ⟨mem,now.2.2,?_⟩
    have near := near_age (j.unit_on follow m mem)
    change (j.data x y).repair.age.val = (j.data x c).repair.age.val ∨
      (j.data x y).repair.age.val = (j.data x c).repair.age.val+1 ∨
      (j.data x c).repair.age.val = (j.data x y).repair.age.val+1 ∨
      ((j.data x c).repair.age.val+1 = j.s.U ∧ (j.data x y).repair.age.val = 0) ∨
      ((j.data x c).repair.age.val = 0 ∧ (j.data x y).repair.age.val+1 = j.s.U) at near
    omega
  obtain ⟨n,paid,⟨_,_,bound⟩,_⟩ := cap
  have ratio : j.s.high ≤ 2*j.s.low := by
    have h := (limits j.s).2.2.2.2
    simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_ofNat] at h ⊢
    linarith [(j.s.low).coe_nonneg]
  change b+(n:Time)*j.s.low ≤ t+j.s.low at paid
  have few : n ≤ 2*L+1 := by
    have cost : (n:Time)*j.s.low ≤ ((2*L+1:ℕ):Time)*j.s.low := by
      have more := mul_le_mul_of_nonneg_left ratio (zero_le : (0:Time) ≤ (L:Time))
      push_cast
      simp only [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
        NNReal.coe_natCast,NNReal.coe_one] at paid len more ab ⊢
      linarith
    have h := le_of_mul_le_mul_right cost (show 0 < j.s.low from j.M.P.pos)
    exact_mod_cast h
  change (j.A.F (j.h x t)).age.val ≤ j.s.U-2*j.s.Q+1+n at bound
  change (j.A.F (j.h x t)).age.val = _ at last
  omega

end
end Gacs.Paper.SteadyBirth
