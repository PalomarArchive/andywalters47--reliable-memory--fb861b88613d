module

public import Gacs.Paper.S17.Meeting

/-! Lemma 17.2 → §20.2. A single physical, addressed member
domain after the charged period. The Purge, guard and age
writer premises on this same history remain explicit. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

def settledAt (A : Scene s S D) (a : Time) (r : Rims s) :=
  rounds A (purged A a) r.length + 2772*A.M.P.upper

def addressed (A : Scene s S D) (x : ℤ) (t : Time) :=
  Thirteen.full (row A x t) ∧
    ∀ i, i < s.Q → (row A x t i).kind = .member ∧ (row A x t i).addr.val = i

/-- The part of 17.2 still needed from the actual Purge,
protection, and clock checks. No assumption of occupation
after the old row or of any terminal sibling link. -/
structure AfterPurge (A : Scene s S D) (z : Issuer s A.M) (p : Portal s A.M)
    (w : S → Bool) (x : ℤ) (r : Rims s) (a : Time) : Prop where
  original : Remnant A x r (purged A a) (sewnAt A a r)
  sweep : Crossing A z p x r (purged A a) (sewnAt A a r)
  clock : Rivets A w x r (purged A a) (settledAt A a r) (sewnAt A a r)
  meet : shoulders A w x r (purged A a) (settledAt A a r) (sewnAt A a r)

/-- From the actual local grants, old pieces and individual
age writes a full, correctly addressed domain is recovered at
one common date within 100,000 upper periods of the island.
The local input obligations are exactly those of AfterPurge
and the indicated rule projections. -/
theorem colony (P : Protocol f) (g : Fills A z p) (w : WritesFace p)
    (k : AfterPurge A z p P.signal x r a) :
    addressed A x (sewnAt A a r) ∧ sewnAt A a r ≤ a+100000*A.M.P.upper := by
  have p₀ := k.sweep.placed g w P k.sweep.duration le_rfl
  have d : Filled A x r (purged A a) (settledAt A a r) :=
    k.sweep.filled k.original g w P le_self_add le_self_add
  refine ⟨⟨⟨⟨?_,fun i h => d.joins P k.original k.clock k.meet h⟩,?_⟩,p₀⟩,healing_budget _ _ _⟩
  · intro i h
    have q : (row A x (sewnAt A a r) i).kind = .member := (p₀ i h).1
    simp [q,Kind.live]
  intro i h
  have q : (row A x (sewnAt A a r) i).addr.val = i := (p₀ i h).2
  rw [index,q,Int.emod_eq_of_lt (by omega) (by omega)]

end
end Gacs.Paper.Seventeen
