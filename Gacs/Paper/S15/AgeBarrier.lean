module

public import Gacs.Paper.S15.Barrier

/-! For D15.9 a traceable cell
is required. Keep that test for the
raw gap-age argument. P.158 needs
a different, stronger assertion. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {a b : Time} {g : Time → OpenGap} {p q i : Event} {ps : List Event}

def tracedOn (g : Time → OpenGap) (p : Event) (ps : List Event) :=
  ∀ i, vertex p ps i → fitsRight A (g i.t) i ∧ inCell A i ∧ traceable A i

def olderThan (g : Time → OpenGap) (a b : Time) (p : Event) (ps : List Event) :=
  ∀ i, vertex p ps i → (atCell A i).kind = .germ → gapAge A g a b < (ageAt A i).val

/-- With a strict separation from
the upper age and traceability on every
current vertex, the condition of 15.9
does exclude all interior vertices. -/
theorem no_interior (z : GapPath A g a b) (h : Chain (routeStep A) p ps q)
    (l : a ≤ p.t) (r : q.t ≤ b)
    (u : tracedOn A g p ps) (e : olderThan A g a b p ps) :
    avoids g p ps := by
  intro i v k
  have f := route_date A h v
  have t : i.t ∈ Set.Icc a b := ⟨l.trans f.1,f.2.trans r⟩
  have m := age_in_gap A (z.gap _ t) (show relevant A (g i.t) i from ⟨k,u i v⟩)
  have y := (gap_age_le A (g := g) (a := a) (b := b)).mp le_rfl i.t t
  exact (e i v m.1).not_ge (m.2.trans y)

/-- Lemma 15.11 on a unit-grid path
with the explicit edge update checks,
current traceability and strict age test
used by the following corollary. -/
theorem crossing_age (d : Grid A) (z : EdgeHistory A g a b) (w : GapPath A g a b)
    (h : Chain (routeStep A) p ps q) (l : a ≤ p.t) (r : q.t ≤ b)
    (u : tracedOn A g p ps) (e : olderThan A g a b p ps) :
    rightOf g p ↔ rightOf g q :=
  no_cross A d z h l r (no_interior A w h l r u e)

def ageClaim (a : Time) (k : ℕ) (g : Time → OpenGap) (i : Event) :=
  inside (g i.t) i.x → fitsRight A (g i.t) i → (atCell A i).kind.live →
    (atCell A i).kind = .germ ∧ rightAgeAt A a k i

def pastAges (a b : Time) (k : ℕ) (g : Time → OpenGap) :=
  ∀ i, i.t ∈ Set.Ico a b → ageClaim A a k g i
def currentAges (a b : Time) (k : ℕ) (g : Time → OpenGap) :=
  ∀ i, i.t ∈ Set.Icc a b → ageClaim A a k g i

/-- Once a row has been checked, the
closed invariant there supplies the open
prefix plus the terminal row. This split
will avoid assuming it at a new edge. -/
theorem split_ages {k : ℕ} (l : a ≤ b) :
    currentAges A a b k g ↔
      pastAges A a b k g ∧ ∀ i, i.t = b → ageClaim A a k g i := by
  constructor
  · intro h
    exact ⟨fun i t => h i ⟨t.1,t.2.le⟩,fun i e => h i (by rw [e]; exact ⟨l,le_rfl⟩)⟩
  rintro ⟨m,n⟩ i ⟨w,t⟩
  exact t.eq_or_lt.elim (n i) (fun f => m i ⟨w,f⟩)

end
end Gacs.Paper.Fifteen
