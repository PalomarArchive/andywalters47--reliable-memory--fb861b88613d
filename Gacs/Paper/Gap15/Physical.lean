module

public import Gacs.Paper.Gap15.SwitchList

/-! G → 15.12 actual service. Recover every old-letter neighborhood from the physical §10 guards. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}

/-- The local records needed for the boundary computation.
All three are projections of one unchanged alphabet. -/
structure Fields (A : Scene s S D) where
  repair : S → Repair s
  delay : S → Counter markDelay
  death : S → Timer p₂
  actor : ∀ z, (repair z).toActor = A.F z

namespace Fields
variable (p : Fields A)

def input (k : Ten.Input S) : Ten.Input (Repair s) :=
  ⟨p.repair k.center,fun j => p.repair (k.side j),k.adjacent⟩
def read (k : Ten.Input S) : FrontRead s :=
  ⟨p.input k,p.delay k.center,p.death k.center⟩
def nearby (x : ℤ) (t : Time) := Ten.neighborhood A.M.L A.M.B (atTime A.h t) x

/-- A real input has the two adjacency flags of its own
geometry. At unit spacing one cannot choose them freely. -/
def physical (i : Ten.Input S) :=
  ∃ w x, i = Ten.neighborhood A.M.L A.M.B w x

/-- Only these field assignments from 14.22 and 15.1 are
used here. Control applies to every surviving exposed edge.
Death service is used only at an exposed member, since a
leading germ and a growing arm need protection under §14.4. -/
def writes :=
  ∀ i z, Ten.produced A.M.L A.M.Tr i z → physical (A := A) i → (p.repair i.center).kind.live →
    (p.repair z).kind.live → anyExposed (p.input i) →
    repairControl (p.input i) (p.delay i.center) =
      ((p.repair z).healing,(p.repair z).decaying,p.delay z) ∧
    ((p.repair i.center).kind = .member →
      (decay (p.input i) (p.death i.center)).2 = some (p.death z))

/-- A single column during the middle of a weak boundary
interval. The proof below derives switches and timer service
from exposure and the deterministic computation checks. -/
structure Open (x : ℤ) (a b : Time) : Prop where
  regular : rightConstant A.h
  finite : finiteSwitches A.h
  high : A.M.P.upper = s.high
  test : passed A.M A.h
  law : p.writes
  bright : ∀ t ∈ Set.Icc a b, A.M.L.present (A.h x t) ∧ (p.repair (A.h x t)).kind.live
  guard : ∀ t ∈ Set.Icc a b, Fourteen.guard A.M A.h x t true
  memberAt : ∀ t ∈ Set.Icc a b, (p.repair (A.h x t)).kind = .member
  edge : ∀ t ∈ Set.Ioo a b, anyExposed (p.input (nearby (A := A) x t))

variable {p} {a b u v : Time} {x : ℤ}

/-- Each surviving read is an actual neighborhood after the
preceding switch. The clock update may depend on that neighborhood. -/
theorem Open.at_step (g : p.Open x a b) (l : a ≤ u)
    (k : switch A.h x u) (e : Seven.nextSwitch A.h x u v) (r : v ≤ b) :
    ∃ i : Ten.Input S, i.center = A.h x u ∧ anyExposed (p.input i) ∧
      Ten.produced A.M.L A.M.Tr i (A.h x v) ∧ physical (A := A) i := by
  have f := e.1.le
  obtain ⟨t,q,h,_,same,w⟩ := observation g.test g.regular g.finite k e
    (g.bright u ⟨l,f.trans r⟩).1 (g.guard v ⟨l.trans f,r⟩)
  have z : 0 < A.M.P.lower/4 := div_pos A.M.P.pos (by norm_num)
  have o := (lt_add_of_pos_right t z).trans_le h
  exact ⟨nearby (A := A) x t,same,g.edge t ⟨l.trans_lt q,o.trans_le r⟩,w,atTime A.h t,x,rfl⟩

/-- A consecutive switch list can be read using the actual
old neighborhoods. The last item needs only its central state. -/
theorem Open.inputs (g : p.Open x a b) (z : Span A.h x a b) :
    ∃ r : ℕ → Ten.Input S, (∀ i, (r i).center = A.h x (z.t i)) ∧
      ∀ i < z.n, anyExposed (p.input (r i)) ∧
        Ten.produced A.M.L A.M.Tr (r i) (A.h x (z.t (i+1))) ∧ physical (A := A) (r i) := by
  have k (i : ℕ) : ∃ r : Ten.Input S, r.center = A.h x (z.t i) ∧
      (i < z.n → anyExposed (p.input r) ∧
        Ten.produced A.M.L A.M.Tr r (A.h x (z.t (i+1))) ∧ physical (A := A) r) := by
    by_cases l : i < z.n
    · obtain ⟨r,h,q⟩ := g.at_step (z.member i l.le).1 (z.seen i l.le)
        (z.consecutive i l) (z.member (i+1) l).2
      exact ⟨r,h,fun _ => q⟩
    · exact ⟨nearby (A := A) x (z.t i),rfl,fun a₀ => False.elim (l a₀)⟩
  choose r h q using k
  exact ⟨r,h,q⟩

end Fields

end
end Gacs.Paper.Gap15
