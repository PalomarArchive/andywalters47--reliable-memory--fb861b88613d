module

public import Gacs.Paper.S15.LeftMove

/-! 15.11 on actual vertices of the first
grid. Carry both directions, for P₁ and
for the backward use on P₂. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {a b : Time} {g : Time → OpenGap} {p q i : Event} {ps : List Event}

structure EdgeHistory (g : Time → OpenGap) (a b : Time) : Prop extends GapBand A g a b where
  size : ∀ t ∈ Set.Icc a b, 0 < width A.M.B (g t)
  advances : ∀ p q : Event, p.t ∈ Set.Icc a b → q.t ∈ Set.Icc a b →
    q.t = p.t+1 → (caseOne A g p q ∨ locallyWide g q p) ∧
      (caseTwo A g p q ∨ locallyWide g p q)

def avoids (g : Time → OpenGap) (p : Event) (ps : List Event) :=
  ∀ i, vertex p ps i → ¬inside (g i.t) i.x

/-- With either a wide overlap or
the corresponding printed update, a
step between two exterior vertices
stays on its original side. -/
theorem same_side (d : Grid A) (z : EdgeHistory A g a b)
    (u : p.t ∈ Set.Icc a b) (v : q.t ∈ Set.Icc a b) (e : routeStep A p q)
    (x : ¬inside (g p.t) p.x) (y : ¬inside (g q.t) q.x) :
    rightOf g p ↔ rightOf g q := by
  have h := z.toGapBand
  constructor
  · intro m
    by_contra c
    have t : leftOf g q := by unfold inside at y; unfold leftOf; unfold rightOf at c; omega
    have r := skip_case A d h u v (z.size _ u) e m t
    rcases (z.advances p q u v r.1.2.1).2 with k|k
    · exact no_skip_two A d k (z.spaced _ v) r
    exact no_skip_wide A k r
  intro m
  by_contra c
  have t : leftOf g p := by unfold inside at x; unfold leftOf; unfold rightOf at c; omega
  exact left_limit A d h u v (z.size _ u) e (fun w => (z.advances p q u v w).1) t m

/-- An original path avoiding all
interior vertices stays on the same side
from its first to its last vertex, including
a zero-link path or a horizontal series. -/
theorem no_cross (d : Grid A) (z : EdgeHistory A g a b)
    (h : Chain (routeStep A) p ps q) (l : a ≤ p.t) (r : q.t ≤ b)
    (k : avoids g p ps) : rightOf g p ↔ rightOf g q := by
  induction h with
  | nil => rfl
  | @step p u q ps e t ih =>
    have m := route_order A (Chain.step e (.nil _))
    have j := (route_order A t).trans r
    have i : avoids g u ps := fun w v => k w (List.mem_cons_of_mem p v)
    exact (same_side A d z ⟨l,(m.trans j)⟩ ⟨l.trans m,j⟩ e
      (k _ List.mem_cons_self) (i _ List.mem_cons_self)).trans (ih (l.trans m) r i)

/-- The geometric hypotheses can be
restricted to the already constructed
time prefix, including its final row. -/
theorem earlier (z : EdgeHistory A g a b) {c : Time} (l : a ≤ c) (u : c ≤ b) :
    EdgeHistory A g a c := by
  have v := Set.Icc_subset_Icc (le_refl a) u
  exact ⟨⟨l,fun t i => z.spaced t (v i),fun t i j k => z.meets t (v i) j (v k)⟩,fun t m => z.size t (v m),
    fun i j d e => z.advances i j (v d) (v e)⟩

end
end Gacs.Paper.Fifteen
