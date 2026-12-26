module

public import Gacs.Paper.S15.Exclusion

/-! L15.8(a), p.150. Keep the raw
address of the originating colony distinct
from the residue within the present colony. -/

@[expose] public section

namespace Gacs.Paper.Fifteen

open MeasureTheory Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} (A : Scene s S D)
    {p q : Event} {j : Bool}

def addrAt (i : Event) := (atCell A i).addr.val
def readingAt (i k : Event) :=
  view A.M.L A.F A.M.B (atTime A.h i.t) k.x

def fromSite (i k : Event) (j : Bool) :=
  i.x = Ten.shift k.x j A.M.B ∧ addrAt A i = addrAt A k + sign j

/-- The chosen explanation is a real
adjacent donor, with unwrapped addresses
and its earlier read letter. -/
theorem from_explanation {caller : Bool → Kind → Prop}
    (x : p.x = Ten.shift q.x j A.M.B)
    (e : explains (readingAt A p q) (atCell A q) caller j) :
    fromSite A p q j ∧ (readingAt A p q).side j = A.F (letter A p) := by
  have k := (location A.M.L A.F (explained _ _ _ _ e).2.2.2.2.2.1).2.2
  have v : (readingAt A p q).side j = A.F (letter A p) := by
    unfold letter; rw [x]; exact k
  have l := e.2.2.1
  rw [v] at l
  exact ⟨⟨x,l⟩,v⟩

/-- Both kinds of transfer preserve
the originating colony, irrespective of
whether the individual offer was fresh. -/
theorem transfer_origin (b : A.M.B = s.B) (e : transfers A p q) :
    Twelve.origin p.x (atCell A p).toHead = Twelve.origin q.x (atCell A q).toHead := by
  have m : ∃ j, fromSite A p q j := by
    rcases e with ⟨_,_,j,h,_,_,_,k⟩|⟨_,_,j,h,_,_,k⟩ <;>
      exact ⟨j,(from_explanation A h k.1).1⟩
  obtain ⟨j,h,k⟩ := m
  have t := (adjacent_origin q.x j (atCell A q).toHead (atCell A p).toHead).mpr k
  unfold consistent at t
  rw [site_eq,← b,← h] at t
  exact t.symm

/-- A live vertical step that retains
its address preserves origin. So does a
horizontal link of one work period. -/
theorem origin_within (b : A.M.B = s.B) (g : Grid A)
    (h : (tall A p q ∧ addrAt A p = addrAt A q) ∨
      (sideways A p q ∧ common (atCell A p) (atCell A q))) :
    Twelve.origin p.x (atCell A p).toHead = Twelve.origin q.x (atCell A q).toHead := by
  rcases h with ⟨v,e⟩|⟨⟨_,j,u,e,_⟩,c⟩
  · unfold Twelve.origin
    rw [v.1.1]
    show _ - addrAt A p * _ = _ - addrAt A q * _
    rw [e]
  have r : q.x = neighborSite s p.x j := by
    rw [neighborSite,← b,g.width]; simpa using u
  rcases Thirteen.positions _ _ j e p.x with ⟨_,t⟩|⟨l,_⟩
  · unfold consistent at t
    rw [←r] at t
    exact t
  exact False.elim (no_both c l)

end
end Gacs.Paper.Fifteen
