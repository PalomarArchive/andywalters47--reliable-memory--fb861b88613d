module

public import Gacs.Paper.S17.SupportView
public import Gacs.Paper.S17.Forward

/-! 17.2 → Waiting.safe. A surviving constantly exposed donor cannot be blocked for any of the three reasons that also trigger the armed fast death rule. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}
variable {o : ℤ} {rim : Rims s} {i : ℕ}
namespace MemberRun
variable (r : MemberRun A x a t) (c : ClearClock f q)
    (ex : ∀ i ∈ Set.Icc a t, anyExposed (readAt f x i))
include r c ex

/-- At every real surviving switch during uninterrupted exposure,
an old mark or an exhausted member immediately sets the mark. -/
theorem arm {i₀ : Time} (l : i₀ ∈ Set.Icc a t) (e : v ∈ Set.Icc a t)
    (step : Gap15.producedAt A x i₀ v)
    (bad : decayAt f x i₀ ∨ Gap15.exhausted (f.repair (A.h x i₀))) :
    decayAt f x v := by
  have read := ex i₀ l
  have law := c.active _ _ step ⟨atTime A.h i₀,x,rfl⟩ (by
    change (f.repair (A.h x i₀)).kind.live
    rw [f.actor]; exact r.active l)
    (by rw [f.actor]; exact r.active e) (Or.inl read)
  have mark := (Gap15.slow_mark _ (f.delay (A.h x i₀)) read).2.1.mpr
    (bad.imp_right Or.inr)
  change Gap15.repairControl (readAt f x i₀) (f.delay (A.h x i₀)) =
    ((f.repair (A.h x v)).healing,(f.repair (A.h x v)).decaying,f.delay (A.h x v)) at law
  rw [law] at mark
  exact mark

/-- If a mark is displayed at an actual switch, all subsequent
reads on this uninterrupted exposed lifetime retain it. -/
theorem persisted (av : a ≤ v) (sw : switch A.h x v)
    (on₀ : decayAt f x v) (vb : v ≤ b) (bt : b ≤ t) : decayAt f x b := by
  by_contra no
  obtain ⟨d,vd,db,flips,off,prev⟩ := firstExit r.ground.regular.right
    r.ground.regular.finite (x:=x) (a:=v) (t:=b)
    (P:=fun z => (f.repair z).decaying = true) vb on₀ no
  obtain ⟨u,su,next₀,latest⟩ := prior r.ground.regular.finite (zero_le.trans_lt vd) flips
  have vu := latest _ vd sw
  have dt := db.trans bt
  have ut := next₀.1.le.trans dt
  obtain ⟨i,ui,lag,_,_,step⟩ := observation r.run.passed r.run.regular r.run.finite
    su next₀ (r.run.occupied _ (av.trans vu) ut) (r.tests _ ⟨av.trans vd.le,dt⟩)
  have id₀ : i < d := (lt_add_of_pos_right _ (div_pos A.M.P.pos (by norm_num : (0:Time)<4))).trans_le lag
  exact off (r.arm c ex ⟨av.trans (vu.trans ui.le),id₀.le.trans dt⟩
    ⟨av.trans vd.le,dt⟩ step (Or.inl (prev i (vu.trans ui.le) id₀)))

/-- At a tested donor with 267 upper periods of subsequent exposure
and survival left, neither a set mark nor either refusal condition
from Algorithm 14.20 is possible. -/
theorem free (fast : priorityKill f w) (l : a+A.M.P.upper ≤ b)
    (e : b+267*A.M.P.upper ≤ t) :
    let y := f.repair (A.h x b)
    y.healing.val < healSpan ∧ y.decaying = false ∧
      ¬(y.doomed = true ∧ s.U - 2*s.Q < y.age.val) := by
  have split : b+A.M.P.upper+266*A.M.P.upper ≤ t := by
    rw [show (267:Time)=1+266 by norm_num,add_mul,one_mul,←add_assoc] at e
    exact e
  have ab : a ≤ b := le_self_add.trans l
  have bt : b+A.M.P.upper ≤ t := le_self_add.trans split
  have old : (f.repair (A.h x b)).kind = .member := by
    rw [f.actor]; exact r.live _ ⟨ab,le_self_add.trans bt⟩
  have no : ¬(decayAt f x b ∨ Gap15.exhausted (f.repair (A.h x b))) := by
    intro bad
    obtain ⟨v,bv,lim,sw,i,ai,iv,eq,step⟩ := r.next_write l bt
    have av := ab.trans bv.le
    have vt := lim.trans bt
    have on₀ := r.arm c ex ⟨ai,iv.trans vt⟩ ⟨av,vt⟩ step (by unfold decayAt at bad ⊢; rwa [eq])
    have service := r.during av vt le_rfl
    refine w.paid service.run (fun _ l₀ e₀ => service.active ⟨l₀,e₀⟩)
      ((add_le_add_left lim _).trans split) ?_
    intro u z vu ut write alive
    exact fast _ _ write ⟨atTime A.h u,x,rfl⟩ (by
      change (f.repair (A.h x u)).kind = .member
      rw [f.actor]; exact service.live _ ⟨vu,ut⟩)
      (r.persisted c ex av sw on₀ vu ut) (ex _ ⟨av.trans vu,ut⟩) alive
  dsimp only
  refine ⟨?_,?_,fun h => no (Or.inr ⟨old,Or.inr h⟩)⟩
  · have z := (f.repair (A.h x b)).healing.isLt
    exact lt_of_le_of_ne (Nat.lt_succ_iff.mp z) (fun q₀ => no (Or.inr ⟨old,Or.inl q₀⟩))
  exact Bool.eq_false_iff.mpr (fun h => no (Or.inl h))

end MemberRun

end
end Gacs.Paper.Seventeen
