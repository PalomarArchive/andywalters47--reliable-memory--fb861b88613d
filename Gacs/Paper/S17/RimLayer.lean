module

public import Gacs.Paper.S17.OuterSister

/-! G → F. At the first surviving ancestral pitch each inward member sees a higher load or is exposed. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

variable {r : Rim} {j : Bool}

/-- No member in a class strictly less than q is present
during the remaining part of this short window. -/
def gone (p : Gap15.Fields A) (r : Rim) (o : ℤ) (a b u : Time) (q : ℕ) :=
  ∀ k < q, ∀ i t, u ≤ t → t ≤ b → ¬Heir p r o (startRim s a) i t k

/-- Removing dates or classes cannot obstruct absence. -/
theorem gone.restrict (e : gone p r o a b u q)
    (l : u ≤ v) (m' : m ≤ q) : gone p r o a b v m :=
  fun k h i t p => e k (h.trans_le m') i t (l.trans p)

/-- When adjacent members have well-founded grant paths,
the outward member has an earlier root, or the same root
with a strictly higher load. The root order is temporal,
so a parent may have died in the meantime. -/
theorem stacked (d : Protocol p) (g : Cooling p r a b 120)
    (l : Heir p r o a (i+1) t q) (f : Heir p r o a i t m)
    (inside : q ≤ 75) (end' : t ≤ b) :
    m < q ∨ (m = q ∧ levelAt p r (i+1) t < levelAt p r i t) := by
  have low := l.distance.1
  have cap := f.limited
  rw [show healSpan=43 by decide] at cap
  cases f with
  | old => left; omega
  | child e _ _ load prev =>
    obtain ⟨bound,same⟩ := prev.ordered d g l (by omega)
      (e.prior.le.trans e.latest) end'
    exact bound.lt_or_eq.imp_right (fun eq => ⟨eq,by have := same eq; omega⟩)

/-- The actual unmasked input used at each observation. -/
def rimRead (p : Gap15.Fields A) (r : Rim) (i : ℕ) (t : Time) :=
  p.input (Fields.nearby (A:=A) (r.place i) t)

namespace RimTests
variable (w : RimTests A o y j a b) (d : Protocol p)
    (clk : ClearClock p Boundary.clearDelay) (orders : germOrders A)
include w d clk orders

/-- The physical branch on an interior member of the first
surviving class. Every sibling ahead must itself belong to
that class, and the real 14.22 input sees its greater load. -/
theorem leastClass (clear : gone p (ray s y j) o a b u q) (limit : q ≤ 75)
    (warm : beginRim s a ≤ u) (now : t ∈ Set.Icc u b)
    (here : Heir p (ray s y j) o (startRim s a) (i+1) t q) :
    anyExposed (rimRead p (ray s y j) (i+1) t) ∨
    (Heir p (ray s y j) o (startRim s a) i t q ∧
      Fourteen.higher (rimRead p (ray s y j) (i+1) t)) := by
  have at₀ := here.current.2
  have h := here.distance.1.trans limit
  have start := warm.trans now.1
  have eligible := (w.geometry.inner (by omega) at₀).2 (Nat.succ_pos i)
  rcases pressure_or_bond p at₀ eligible with e|⟨bond,read⟩
  · exact Or.inl e
  rw [w.aheadAt] at bond read
  have act := w.outer d.table h start now.2 at₀ bond
  obtain ⟨m,same⟩ := w.classify d clk orders (by omega)
    ((geared s a).trans_le start) now.2 act
  obtain ⟨eq,high⟩ := (stacked d (w.nonrise clk) here same limit now.2).resolve_left
    (fun lt => clear _ lt _ _ now.1 now.2 same)
  subst m
  refine Or.inr ⟨same,!j,fun q => eligible (by
    have h := q.2
    rwa [show ((rimRead p (ray s y j) (i+1) t).center).toHead =
      (atCell A ⟨(ray s y j).place (i+1),t⟩).toHead from
      congrArg (fun z => z.toCell.toHead) (p.actor _)] at h),?_⟩
  unfold rimRead
  rw [read]
  exact high

end RimTests

end
end Gacs.Paper.Seventeen.Locus
