module

public import Gacs.Paper.S17.LineOfSupport

/-! 17.2 → Crossing.steady. The two sides of the real donor are braced until its child first disappears. Only contacts while both parties are actual members are transported. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}

namespace RepairInterval
variable (r : RepairInterval A Y a t)
    (p : Protocol f) (c : ClearClock f q) (cost : t < a+(q:Time)*A.M.P.lower)
include r p c cost

/-- The donor's rear is always supported by a retained member or is a true
end. Old shoulders use their original contact. A more recent donor instead
uses its own, lower-ranking, donor. -/
theorem behind (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v)
    (e : b ≤ d) (T : d ≤ t) (small : loadAt f ⟨x,b⟩ ≤ n)
    (ind : beneath f Y a d n) {i : Time} (vi : v ≤ i) (k : i ≤ d) :
    supportsAt (neighborsAt A (near A x j) i) j ∨
      endCell j (A.F (A.h (near A x j) i)).toHead := by
  have y₀ := r.payer _ x₀ j _ _ _ l (e.trans T) m
  have Y₁ := r.paid p c cost x₀ m l e T small ind
  have ai := l.le.trans vi
  have it := k.trans T
  have clean := (r.tests _ y₀).check (Or.inl rfl) ai it
  by_cases old : member A (near A x j) a
  · have pre := r.initial y₀ old ai it
    rcases r.rear _ x₀ (r.empty x₀ m l (e.trans T) p) j y₀ old with term|⟨z₀,alive,contact⟩
    · right
      unfold endCell
      rw [pre.fixed p.table]
      exact term
    have rear₀ := r.initial z₀ alive ai it
    exact .inl (sibling_support r.ground clean
      (r.glue _ y₀ j z₀ a i le_rfl it pre rear₀ contact) (rear₀.live _ ⟨ai,le_rfl⟩))
  obtain ⟨h,w,aw,g,Z⟩ := r.grandparent p c cost x₀ m l e T small ind old
  have z₀ := r.payer _ y₀ j _ _ _ aw (Y₁.first.trans T) g
  have wi := g.ordered.trans (m.before.le.trans vi)
  have G := (g.parent r.ground p (r.tests _ y₀) aw (wi.trans it)).2
  have W : MemberRun A (near A x j) w u := ⟨r.ground,g.ordered,g.held,fun _ hi =>
    (r.tests _ y₀).check (Or.inl rfl) (aw.le.trans hi.1) (hi.2.trans (Y₁.first.trans T))⟩
  have Z₁ := Z.during g.before.le wi k
  exact .inl (sibling_support r.ground clean (r.glue _ y₀ j z₀ w i aw.le it
    (W.paste (Y₁.until (m.before.le.trans vi) k)) Z₁ G) (Z₁.live _ ⟨wi,le_rfl⟩))

/-- A child's original contact protects its donor on the forward side
at every tested read up to the first loss. The other side is protected
by the rear calculation. -/
theorem braces (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v)
    (e : b ≤ d) (T : d ≤ t) (small : loadAt f ⟨x,b⟩ ≤ n)
    (ind : beneath f Y a d n) {i : Time} (child : MemberRun A x v i) (k : i ≤ d) :
    braced (neighborsAt A (near A x j) i) := by
  have y₀ := r.payer _ x₀ j _ _ _ l (e.trans T) m
  have Y₁ := r.paid p c cost x₀ m l e T small ind
  intro dir
  by_cases same : dir = j
  · subst dir
    exact r.behind p c cost x₀ m l e T small ind child.first k
  have other : dir = !j := by cases dir <;> cases j <;> first | rfl | exact (same rfl).elim
  subst dir
  have G := (m.parent r.ground p (r.tests _ x₀) l (m.ordered.trans (e.trans T))).2
  have obs := r.glue _ x₀ j y₀ v i l.le (k.trans T) child (Y₁.during m.before.le child.first k) G
  have back : near A (near A x j) (!j) = x := Gap15.back_site A x j
  left
  refine sibling_support r.ground (Y₁.tests _ ⟨m.before.le.trans child.first,k⟩) ?_ ?_
  · unfold Gap15.neighborsAt
    rw [back]
    exact Thirteen.swap _ _ j obs
  rw [back]
  exact child.live _ ⟨child.first,le_rfl⟩

end RepairInterval

end
end Gacs.Paper.Seventeen
