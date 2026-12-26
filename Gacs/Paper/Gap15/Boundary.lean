module

public import Gacs.Paper.Gap15.Excursion
public import Gacs.Paper.Gap15.Visits

/-! G → 15.12 and 15.16. Start with raw visits, actual local guards and real revivals, before compressing retries. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n : ℕ}

/-- A specific local animation, not a chosen path label. The
§10 observation, passive timer and output all use one history. -/
def created (p : Fields A) (delay : S → Counter p₁) (x y : ℤ) (d c : Time) :=
  ∃ t < c, ∃ j, let raw := Fields.nearby (A := A) y t
    let u := ports A.M.L raw
    Ten.produced A.M.L A.M.Tr raw (A.h y c) ∧
    u.side j = A.h x d ∧ Seventeen.reviver (p.input u) j (delay u.center) = .animate ∧
    (p.repair (A.h y c)).healing = Seventeen.revivedCount (p.input u) j (delay u.center)

/-- Raw directed boundary movements. Time n+1 closes the last
visible interval. The first and last sampled switches can lie up
to three dwells inside each interval. During a return the supporting
site is watched under the actual exposed-or-higher test.
There is no input bound on the number of moves, retries, or time. -/
structure Boundary (p : Fields A) (n : ℕ) extends Route n where
  origin : ℤ
  delay : S → Counter p₁
  time : ℕ → Time
  start : ℕ → Time
  stop : ℕ → Time
  ordered : ∀ i ≤ n, time i ≤ time (i+1)
  left : ∀ i ≤ n, start i ≤ time i + 3*s.high
  right : ∀ i ≤ n, time (i+1) ≤ stop i + 3*s.high
  samples : ∀ i ≤ n, start i ≤ stop i ∧
    switch A.h (origin+x i*s.B) (start i) ∧ switch A.h (origin+x i*s.B) (stop i)
  surface : ∀ i ≤ n, ∀ t ∈ Set.Ioo (start i) (stop i),
    anyExposed (p.input (Fields.nearby (A := A) (origin+x i*s.B) t))
  serviceKind : ∀ j i, i ≤ n → toRoute.visit j i →
    ∀ t ∈ Set.Ico (start j) (stop i), (p.repair (A.h (origin+x i*s.B) t)).kind = .member
  parent : ∀ j i, i ≤ n → toRoute.visit j i →
    start j ≤ start i ∧ p.Watch (origin+x i*s.B) (start j) (stop i)
  heal : ∀ i < n, x (i+1) = x i-1 →
    created p delay (origin+x i*s.B) (origin+x (i+1)*s.B) (stop i) (start (i+1))

namespace Boundary
variable {p : Fields A} (b : Boundary p n) {i j : ℕ}

def site (i : ℕ) := b.origin+b.x i*s.B
def first (i : ℕ) := p.repair (A.h (b.site i) (b.start i))
def last (i : ℕ) := p.repair (A.h (b.site i) (b.stop i))
def markedAt (i : ℕ) := (b.first i).decaying

/-- All spatial labels in a return refer to the same physical site. -/
theorem site_eq (h : b.toRoute.visit j i) : b.site j = b.site i := by
  rw [site,site,h.2.1]

/-- The switch sequence on the supporting parent includes its
earlier visit, any turnarounds, and the final exposed leg. -/
theorem span (h : i ≤ n) (l : b.toRoute.visit j i) :
    Nonempty (Sequence p (b.site i) (b.start j) (b.stop i)) := by
  have e := (b.samples j (l.1.trans h)).2.1
  change switch A.h (b.site j) _ at e
  rw [b.site_eq l] at e
  obtain ⟨u,g⟩ := b.parent j i h l
  exact g.sample (u.trans (b.samples i h).1) e (b.samples i h).2.2

/-- Across a return and its final exposed interval the number
in the first and last physical letters agrees. -/
theorem preserve (h : i ≤ n) (l : b.toRoute.visit j i) :
    (b.last i).healing = (b.first j).healing := by
  obtain ⟨z⟩ := b.span h l
  have e := z.retained z.n le_rfl
  rw [(z.state z.n).1,z.last,(z.state 0).1,z.first] at e
  unfold last first
  rw [b.site_eq l]
  exact e

/-- Any outward movement raises the observed number by one
and has an unmarked donor at its last observed switch. -/
theorem birth (h : i < n) (l : b.x (i+1) = b.x i-1) :
    (b.first (i+1)).healing.val = (b.last i).healing.val+1 ∧
    (b.last i).decaying = false := by
  obtain ⟨t,_,j,_,e,g,w⟩ := b.heal i h l
  obtain ⟨_,_,k,_,v,_⟩ := Seventeen.reviver_data _ _ _ g
  simp only [Fields.input,e] at k v w
  unfold first last site
  rw [w]
  exact ⟨v,k⟩

end Boundary

end
end Gacs.Paper.Gap15
