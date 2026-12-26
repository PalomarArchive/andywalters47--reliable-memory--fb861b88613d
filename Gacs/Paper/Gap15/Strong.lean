module

public import Gacs.Paper.Gap15.Surviving

/-! G → 15.16. Tie noncrossing to physical D14.5 parents, strong left links and the actual history of the cells. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x y : ℤ} {a u t : Time}

/-- The parental half of D15.15 at the creation date.
The parent is assigned by D14.5, including the germ case.
The raw letter has to be the one actually installed. -/
def bornBy (A : Scene s S D) (x : ℤ) (t : Time) (j : Bool) :=
  switch A.h x t ∧ ∃ u < t, leftValue A.h x t (A.h x u) ∧
    producedAt A x u t ∧
    Fourteen.parent (seen A x u) (atCell A ⟨x,t⟩) (issuer A x u t) j

/-- Simultaneous siblinghood at the two physical positions,
listed in spatial order. -/
def joined (A : Scene s S D) (y : ℤ) (t : Time) :=
  siblings (atCell A ⟨y-A.M.B,t⟩) (atCell A ⟨y,t⟩) true

/-- D15.15 for the link immediately to the left of y. The
same link has survived two upper periods or has persisted
from an actual animation of one endpoint by the other. -/
def strongLeft (A : Scene s S D) (y : ℤ) (t : Time) :=
  ∃ a ≤ t, (∀ u ∈ Set.Icc a t, joined A y u) ∧
    (a+2*A.M.P.upper ≤ t ∨ bornBy A (y-A.M.B) a true ∨ bornBy A y a false)

/-- The left limit used at an inward death. -/
def leftBefore (A : Scene s S D) (y : ℤ) (t : Time) :=
  ∃ a < t, ∀ u ∈ Set.Ioo a t, strongLeft A y u

/-- At the installation time itself, actual siblinghood and
the explaining right parent already give a strong left link. -/
theorem Ingress.strong (e : Ingress A x u t true) (l : u < t) (h : switch A.h x t)
    (r : siblings (atCell A ⟨x,t⟩) (atCell A ⟨near A x true,t⟩) true) :
    strongLeft A (near A x true) t := by
  have k : near A x true - A.M.B = x := by simp [near,Ten.shift]
  refine ⟨t,le_rfl,?_,Or.inr (Or.inl ?_)⟩
  · rintro v ⟨p,q⟩
    unfold joined
    rwa [le_antisymm q p,k]
  rw [k]
  exact ⟨h,u,l,⟨u,l,fun _ a b => e.2.2.2 _ ⟨a.le,b⟩⟩,e.1,e.rightParent⟩

def physical (_A : Scene s S D) (o : ℤ) (i : ℤ) := o+i*s.B

/-- Both traces use the very same sites, clock, physical
letter history and left-limit sibling predicate. -/
def band (A : Scene s S D) (o : ℤ) : BandData :=
  ⟨fun i t => (atCell A ⟨physical A o i,t⟩).kind.live,
   fun i t => leftBefore A (physical A o i) t⟩

end
end Gacs.Paper.Gap15
