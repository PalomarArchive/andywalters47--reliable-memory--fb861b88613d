module

public import Gacs.Paper.Frontier.TraverseBehind

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty
open scoped Classical ENNReal Control
noncomputable section

namespace Traverse
open Control Stage
set_option maxHeartbeats 820000
variable {p : Design} {δ : ℝ} {j : Stage p δ} {x y z : ℤ} {a t b u : Time} {i : Bool} {n : ℕ}
local notation "H" => j.M.P.upper
local notation "L" => j.M.P.lower
local notation "B₀" => j.M.B
local notation "W₀" => (B p.plan.R (j.n+1):ℤ)
local notation "D₀" => (SelfOrg.due p.plan j.n n : Time)
variable {r v : Time} {k : ℕ}

/-- The window that would have to remain dark for the long-resident
exception. The flag i now points *back*, toward the only donor. -/
structure Shadow (j : Stage p δ) (x : ℤ) (i : Bool) (a t : Time) : Prop where
  wide : Gap15.funded j.s
  late : j.M.P.upper < a
  shield : paid j x a t
  dark : ∀ u ∈ Set.Icc a t, (j.data x u).kind = .latent
  empty : ¬encounter j x (!i) a t

theorem rearStrip (rear : Ten.nearSide B₀ x i y) : |y-x| ≤ 3*(B₀:ℤ) := by
  rw [abs_le]
  cases i <;> simp [Ten.nearSide] at rear <;> omega

theorem single (rear : Ten.nearSide B₀ x i y) (other : Ten.nearSide B₀ x i z)
    (site : j.present x u) (py : j.present y u) (pz : j.present z u) : y = z := by
  have l : Gacs.Paper.separated j.M.L.vacancy B₀ (atTime j.h u) := j.ground.regular.legal u
  have := l _ _ site py
  have h := l _ _ py site
  have d := l _ _ site pz
  have w := l _ _ pz site
  have e := l _ _ py pz
  have f := l _ _ pz py
  cases i <;> simp [Ten.nearSide] at rear other <;> omega

namespace Shadow
variable {w : Time} (m : Shadow j x i a t)
include m

theorem on (h : u ∈ Set.Icc a t) : j.present x u :=
  (p.present j.n _).mpr (by change (j.data x u).kind ≠ .vac; rw [m.dark _ h]; decide)

theorem readBack (time : a+2*H ≤ u) (endAt : u ≤ t) :
    ∃ w, a ≤ w ∧ w ≤ u ∧ u < w+2*H ∧ Follows (j.inputAt x w) (j.data x u) := by
  have h : a+H+H ≤ u := by rwa [two_mul,←add_assoc] at time
  have au : a ≤ u := le_self_add.trans (le_self_add.trans h)
  obtain ⟨v,after,vu,lag,sw,eq⟩ := stamp (j:=j) h
    (fun _ d => m.shield.site ⟨le_self_add.trans d.1,d.2.trans endAt⟩)
    (m.on ⟨au,endAt⟩)
  have z : IntervalChecks j.M j.h x a t :=
    ⟨j.ok.2,j.ground.regular.right,j.ground.regular.finite,
      fun _ l r => m.on ⟨l,r⟩,fun _ l r => m.shield.site ⟨l,r⟩⟩
  obtain ⟨q,aq,_,vq,_,w,qw,wv,_,act⟩ := recent_switch after.le (vu.trans endAt) sw z
  refine ⟨w,aq.trans qw.le,wv.trans vu,?_,?_⟩
  · rw [two_mul,←add_assoc]
    exact lag.trans (add_lt_add_left (vq.trans_lt (add_lt_add_left qw _)) _)
  unfold Stage.data
  rw [eq]
  exact j.physical _ _ _ act

theorem behind (h : u ∈ Set.Icc a t) {b : Bool} (live : ((j.inputAt x u).side b).2.kind.live) :
    b = i := by
  by_contra ne
  have eq : b = !i := by cases b <;> cases i <;> simp_all
  obtain ⟨z,up,near,_⟩ := sender live
  exact m.empty ⟨u,h,m.on h,z,eq ▸ near,up⟩

theorem obtainOrder (wu : w ≤ u) (wu0 : a+H ≤ w) (ut : u ≤ t)
    (action : Follows (j.inputAt x w) (j.data x u)) :
    demand (j.inputAt x w) i ∧ ∃ y, Ten.nearSide B₀ x i y ∧
      ((j.inputAt x w).side i).2 = j.data y w ∧
      ((j.inputAt x w).adjacent i = true → y = Ten.shift x i B₀) ∧
      (j.data y w).kind.live ∧ (j.data y w).death.dying = false ∧ safeAge (j.data y w) := by
  have h : w ∈ Set.Icc a t := ⟨le_self_add.trans wu0,wu.trans ut⟩
  obtain ⟨b,q⟩ := held action (m.dark _ h) (m.dark _ ⟨h.1.trans wu,ut⟩)
  have eq := m.behind h (real action.clean q)
  subst b
  obtain ⟨y,py,near,src,adj⟩ := sender (real action.clean q)
  refine ⟨q,y,near,src,fun a => (adj.mp a).1,?_⟩
  rw [←src]
  apply shoulder action.clean m.wide q
  intro germ wish
  rw [src] at germ wish ⊢
  obtain ⟨_,_,_,pre⟩ := priorEffect m.late wu0
    (fun _ d => m.shield y (rearStrip (j:=j) near) _ ⟨d.1,d.2.trans h.2⟩)
    py (fun init => Kind.noConfusion (init.1.symm.trans germ))
  exact germMargin pre germ wish

end Shadow

end Traverse

end
end Gacs.Paper.Frontier
