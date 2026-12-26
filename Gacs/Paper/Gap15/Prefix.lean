module

public import Gacs.Paper.Gap15.Strip

/-! G → 15.16. Locate older arrivals at their actual read time, where the visible strip may differ from the final one. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {n i j : ℕ}
    {p : Fields A} {o x : ℤ} {t : Time}

namespace Boundary
variable (b : Boundary p n)

/-- Stop the recorded route at any intermediate position.
No recalculation of the physical states is involved. -/
def beforeEnd (h : i ≤ n) : Boundary p i where
  toRoute := ⟨b.x,fun u e => b.jump u (e.trans_le h)⟩
  origin := b.origin
  delay := b.delay
  time := b.time
  start := b.start
  stop := b.stop
  ordered := fun k l => b.ordered k (l.trans h)
  left := fun k l => b.left k (l.trans h)
  right := fun k l => b.right k (l.trans h)
  samples := fun k l => b.samples k (l.trans h)
  surface := fun k l => b.surface k (l.trans h)
  serviceKind := fun r k l v => b.serviceKind r k (l.trans h) v
  parent := fun r k l v => b.parent r k (l.trans h) v
  heal := fun k l v => b.heal k (l.trans_le h) v

/-- An observation strictly before the terminal date belongs
to a definite visible interval. Zero-length visits are skipped. -/
theorem locate (u : b.time 0 ≤ t) (v : t < b.time (n+1)) :
    ∃ j ≤ n, b.time j ≤ t ∧ t < b.time (j+1) := by
  have k : ∃ j, j ≤ n ∧ t < b.time (j+1) := ⟨n,le_rfl,v⟩
  obtain ⟨l,r⟩ := Nat.find_spec k
  refine ⟨Nat.find k,l,?_,r⟩
  cases h : Nat.find k with
  | zero => exact u
  | succ m =>
    exact le_of_not_gt fun g => Nat.find_min k (by omega : m < Nat.find k) ⟨by omega,g⟩

/-- After the last passage at a site the physical boundary
at every later read is strictly further inward than that site. -/
theorem further (l : b.site 0 ≤ x) (r : x < b.site n)
    (h : j ≤ n) (d : b.crossedAt x < t) (v : t < b.time (j+1)) :
    x < b.site j := by
  by_contra! m
  have k := b.finalVisit l r
  have a := b.time_mono (Nat.succ_le_succ k.1.le) (Nat.succ_le_succ (k.2.2 j h m))
  exact (d.trans v).not_ge a

/-- Use the same clear envelope for every earlier prefix.
Only the physically visited strips require the §10 tests. -/
def surveyed (o : ℤ) := ∀ i (h : i ≤ n), (b.beforeEnd h).Survey o

/-- Local measurement of an older arrival at a visible edge.
The donor lies on the fixed left cut or the actual moving right
edge, not at an arbitrary point behind it. -/
structure Border (b : Boundary p n) (o origin : ℤ) (k j : ℕ) (r q : Event) : Prop where
  span : b.time j ≤ r.t ∧ r.t < b.time (j+1)
  side : r.x = (b.strip o).l ∨ r.x = b.site j
  clear : (b.strip o).l < q.x ∧ q.x < b.site j
  donor : anomalous A origin (b.time 0) k r
  child : anomalous A origin (b.time 0) k q
  atEnd : r.x = b.site j → b.time (j+1) ≤ q.t → (j = n ∧ q.t ≤ b.time (n+1)) ∨
    ¬(atCell A ⟨r.x,b.time (j+1)⟩).kind.live
  act : ∃ z d, r.t+s.low/4 ≤ z ∧ z ≤ q.t ∧ switch A.h q.x z ∧ A.h q.x q.t = A.h q.x z ∧
    z < r.t+A.M.P.upper ∧ r.x = near A q.x d ∧ Ingress A q.x r.t z d

end Boundary

end
end Gacs.Paper.Gap15
