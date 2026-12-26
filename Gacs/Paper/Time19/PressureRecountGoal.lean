module

public import Gacs.Paper.Time19.PressureBoundEnds

@[expose] public section

namespace Gacs.Paper.Frontier.Time19.Chase
open Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Seventeen Nineteen Twenty Lift21
open scoped Classical Control
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
noncomputable section

namespace Pressure
open Control
open Ten (Input)

variable {g : Goal} {e : Round g} {s : Level}

def agePhase (d : D s) := d.core.val.age.val - d.core.val.stageStart.val

def beforeSize (d : D s) := d.kind = .germ ∧ d.core.val.age.val+1 < threshold d

def sameCount (d b : D s) :=
  beforeSize d ∧ ¬gGrowing d.core.val ∧ d.core.val.addr = b.core.val.addr ∧
    d.core.val.size = b.core.val.size ∧ d.core.val.stageStart = b.core.val.stageStart ∧
    d.core.val.stageEnd = b.core.val.stageEnd

def Predecessor : Prop :=
  Seeded → ∀ g (e : Round g) y, near (installed g).plan e.j.n e.x y →
    ∀ q ≤ e.stop, beforeSize (e.j.data y q) → 2 ≤ agePhase (e.j.data y q) →
    ∃ u, ⌊u⌋₊ < ⌊q⌋₊ ∧ u+e.j.s.low/4 ≤ q ∧
      Follows (sight e.j y u) (e.j.data y q) ∧ sameCount (e.j.data y u) (e.j.data y q) ∧
      agePhase (e.j.data y q) ≤ agePhase (e.j.data y u)+1 ∧
      ∀ t ∈ Set.Icc u q, e.j.h y t = e.j.h y u ∨ e.j.h y t = e.j.h y q

section
variable {g : Goal} {e : Round g} {q u : Time}

/-- The record at y shown at q was written, at some v, from what was read at u. -/
def Step (e : Round g) (y : ℤ) (u q : Time) : Prop :=
  ∃ v, u < v ∧ v ≤ q ∧ v < u+e.j.s.high ∧ (∀ t, u ≤ t → t < v → e.j.h y t = e.j.h y u) ∧
    ∀ t, v ≤ t → t ≤ q → e.j.h y t = e.j.h y q

theorem Step.lt {y : ℤ} (s : Step e y u q) : u < q := by
  obtain ⟨v,a,b,_⟩ := s; exact a.trans_le b

theorem Step.either {y : ℤ} (s : Step e y u q) : ∀ t ∈ Set.Icc u q, e.j.h y t = e.j.h y u ∨ e.j.h y t = e.j.h y q := by
  obtain ⟨v,a,b,_,x,z⟩ := s
  intro t ht
  rcases lt_or_ge t v with l|l
  · exact .inl (x t ht.1 l)
  · exact .inr (z t l ht.2)

end

end Pressure

end
end Gacs.Paper.Frontier.Time19.Chase
