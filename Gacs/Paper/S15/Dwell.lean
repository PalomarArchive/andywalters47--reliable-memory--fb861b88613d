module

public import Gacs.Paper.S15.Progress
public import Gacs.Paper.S14.Dwell

/-! The vertical costs in L15.8(b). On
the first grid they hold from switch times
alone. On later levels the applicable dwell
test needs its actual clear support. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event}

def tall (p q : Event) :=
  vertical A p q ∧ switch A.h p.x p.t ∧ switch A.h q.x q.t

def dwellTest (p q : Event) := tall A p q →
  A.M.L.present (A.h p.x p.t) ∧ Fourteen.guard A.M A.h p.x q.t false

def charged (p q : Event) := tall A p q → p.t+A.M.P.lower ≤ q.t

/-- The first grid needs no extra damage
test to charge a full lower period between
the two switches of a long vertical link. -/
theorem grid_charge (g : Grid A) (p q : Event) : charged A p q := by
  rintro ⟨h,l,r⟩
  obtain ⟨m,a⟩ := switches_integer g.held l
  obtain ⟨n,b⟩ := switches_integer g.held r
  have k := h.2.1
  rw [a,b] at k
  have d : m+1 ≤ n := Nat.succ_le_of_lt (Nat.cast_lt.mp k)
  rw [a,b,g.period]
  change (m:Time)+1 ≤ n
  exact_mod_cast d

/-- Two switch endpoints of a vertical
link are consecutive switching dates. -/
theorem consecutive (h : tall A p q) : Seven.nextSwitch A.h p.x p.t q.t := by
  refine ⟨h.1.2.1,?_,?_⟩
  · rw [h.1.1]
    exact h.2.2
  intro t l r
  by_contra! d
  exact h.1.2.2.2.2 t ⟨l,d⟩ r

/-- At other levels the direct guard at the upper date
covers the anchor of the actual occupied pair. -/
theorem test_charge (m : passed A.M A.h) (f : dwellTest A p q) : charged A p q := by
  intro h
  obtain ⟨c,g⟩ := f h
  exact Fourteen.lower m h.2.1 (consecutive A h) c g

/-- All the printed parental edges as
well as the p.150 germ transfers cost
at least half the lower period. -/
theorem slow_price (e : slowStep A p q) (c : charged A p q) :
    p.t+A.M.P.lower/2 ≤ q.t := by
  rcases e with (h|h)|h
  · exact (add_le_add_right (half_le_self zero_le) _).trans (c h)
  · exact h.1
  exact h.1

end
end Gacs.Paper.Fifteen
