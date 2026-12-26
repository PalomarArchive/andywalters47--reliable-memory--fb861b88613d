module

public import Gacs.Paper.S17.Retention

/-! 17.2 → Crossing.steady. A renewed contact needs two actual paths to the surviving colony, even if other grants were lost in the meantime. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground atCell)
open Gap15 (Protocol ClearClock near loadAt)
variable {s : Level} {S D : Type} {A : Scene s S D} {x y : ℤ} {Y : Set ℤ} {j : Bool}
    {a b u v d t : Time} {f : Gap15.Fields A} {q n : ℕ} {w : Purging A}

/-- A finite straight line of actual sibling links at b, ending at a
retained member of the original rim. Each intervening member was missing at a. -/
inductive RimRoot (A : Scene s S D) (Y : Set ℤ) (a b : Time) (j : Bool) : ℤ → Prop
  | old {x : ℤ} : x ∈ Y → member A x a → member A x b → RimRoot A Y a b j x
  | link {x : ℤ} : x ∈ Y → ¬member A x a → member A x b → Gap15.neighborsAt A x j b →
      RimRoot A Y a b j (near A x j) → RimRoot A Y a b j x

/-- A rooted line begins at an actual member inside the tested region. -/
theorem RimRoot.on (z : RimRoot A Y a b j x) : x ∈ Y ∧ member A x b := by
  cases z with
  | old y _ m => exact ⟨y,m⟩
  | link y _ m _ _ => exact ⟨y,m⟩

/-- The same successful grant explains all later observations before
the holder's first loss. -/
theorem Restored.more (m : Restored A x j u v b) (r : MemberRun A x b d) :
    Restored A x j u v d := by
  refine ⟨m.before,m.short,m.started,m.born,m.ordered.trans r.first,?_⟩
  intro y h
  rcases le_total y b with a₀|a₀
  · exact m.held _ ⟨h.1,a₀⟩
  exact r.live _ ⟨a₀,h.2⟩

namespace RepairInterval
variable (r : RepairInterval A Y a t) (p : Protocol f)
include r p

/-- Transport the original sibling grant exactly to the end of two
recorded lifetimes. -/
theorem given (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v) (e : b ≤ t)
    (live : MemberRun A (near A x j) u b) : Gap15.neighborsAt A x j b := by
  have y₀ := r.payer _ x₀ j _ _ _ l e m
  have h := (m.parent r.ground p (r.tests _ x₀) l (m.ordered.trans e)).2
  have held : MemberRun A x v b :=
    ⟨r.ground,m.ordered,m.held,fun _ z =>
      (r.tests _ x₀).check (Or.inl rfl) (l.le.trans z.1) (z.2.trans e)⟩
  exact r.glue _ x₀ j y₀ v b l.le e held (live.during m.before.le m.ordered le_rfl) h

/-- A retained parent and its living child produce a line with one
additional site toward the gap, provided the parent has a rooted line. -/
theorem step_root (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v) (e : b ≤ t)
    (live : MemberRun A (near A x j) u b) (rear : RimRoot A Y a b j (near A x j)) :
    RimRoot A Y a b j x :=
  .link x₀ (r.empty x₀ m l e p) (m.held _ ⟨m.ordered,le_rfl⟩)
    (r.given p x₀ m l e live) rear

/-- The original donor is protected on both sides when the current child
still lives and the donor itself has a rooted line or is an old shoulder. -/
theorem safe_root (x₀ : x ∈ Y) (m : Restored A x j u v b) (l : a < v) (e : b ≤ t)
    (live : MemberRun A (near A x j) u b) (rear : RimRoot A Y a b j (near A x j)) :
    braced (neighborsAt A (near A x j) b) := by
  have covered := live.tests b ⟨live.first,le_rfl⟩
  intro dir
  by_cases dir₀ : dir = j
  · subst dir
    cases rear with
    | link _ _ _ pair z => exact .inl (sibling_support r.ground covered pair z.on.2)
    | old y₀ init _ =>
      have early := l.le.trans m.ordered
      have pre := r.initial y₀ init early e
      rcases r.rear _ x₀ (r.empty x₀ m l e p) j y₀ init with edge|⟨z₀,start,pair⟩
      · right
        change index (A.F (A.h (near A x j) b)).toHead = _
        rw [pre.fixed p.table]
        exact edge
      have held := r.initial z₀ start early e
      exact .inl (sibling_support r.ground covered (r.glue _ y₀ j z₀ a b le_rfl e pre held pair)
        (held.live _ ⟨early,le_rfl⟩))
  have other : dir = !j := by cases dir <;> cases j <;> first | rfl | exact (dir₀ rfl).elim
  subst dir
  have back : near A (near A x j) (!j) = x := Gap15.back_site A x j
  left
  refine sibling_support r.ground covered ?_ ?_
  · unfold Gap15.neighborsAt
    rw [back]
    exact Thirteen.swap _ _ j (r.given p x₀ m l e live)
  rw [back]
  exact m.held _ ⟨m.ordered,le_rfl⟩

end RepairInterval

end
end Gacs.Paper.Seventeen
