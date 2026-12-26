module

public import Gacs.Paper.Gap15.Ingress
public import Gacs.Paper.S15.Offers

/-! G → 15.16. Use a unique moving-edge parent, and the direction restriction at either edge. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D}
    {x : ℤ} {u t : Time} {j : Bool}

/-- Animation explanation according to which type of letter
actually came into existence. -/
def issuer (A : Scene s S D) (x : ℤ) (u t : Time) :=
  if (atCell A ⟨x,t⟩).kind = .germ then germCall (seen A x u) else A.call (seen A x u)

namespace Ingress

/-- The local caller is determined by the output kind. -/
theorem explainsAt (d : Ingress A x u t j) :
    explains (seen A x u) (atCell A ⟨x,t⟩) (issuer A x u t) j := by
  unfold issuer
  rcases d.2.1 with ⟨k,q⟩|⟨k,q⟩ <;> simpa [k] using q

/-- When the retained donor lies on the right, its explanation
is unique. It is the actual D14.5 parent even in the presence of
an arbitrary competing offer at the other end. -/
theorem rightParent (d : Ingress A x u t true) :
    Fourteen.parent (seen A x u) (atCell A ⟨x,t⟩) (issuer A x u t) true := by
  apply sole_parent _ _ _ _ d.explainsAt
  intro h
  apply d.2.2.1 rfl
  unfold issuer at h
  rcases d.2.1 with ⟨k,_⟩|⟨k,_⟩
  · exact Or.inl ⟨k,by simpa [k] using h⟩
  · exact Or.inr ⟨k,by simpa [k] using h⟩

/-- The donor in the explaining input is the letter at the
physical site, and it had not announced its death at this read. -/
theorem observed (d : Ingress A x u t j) :
    (seen A x u).side j = A.F (A.h (near A x j) u) ∧
    (A.F (A.h (near A x j) u)).dying.self = false := by
  obtain ⟨_,_,_,p,_,a,_⟩ := explained _ _ _ _ d.explainsAt
  have e : (seen A x u).side j = A.F (A.h (near A x j) u) := (location A.M.L A.F a).2.2
  exact ⟨e,e ▸ p⟩

/-- A member uses the actual direction test with the central Δ
allowance. A properly authored germ offer has the printed strict
direction and so passes the same weaker test. -/
theorem permittedSide (d : Ingress A x u t j) (f : Table A)
    (a : directedWishes (A.F (A.h (near A x j) u))) :
    Seventeen.directionOK j (atCell A ⟨near A x j,u⟩) := by
  change Seventeen.directionOK j (A.F (A.h (near A x j) u)).toCell
  rw [← d.observed.1] at a ⊢
  rcases d.2.1 with ⟨k,q⟩|⟨k,q⟩
  · have g := a (q.2.2.2.1.2.2.1.mp k) (!j) q.1.2.2
    left
    cases j <;> simp [towards] at g ⊢ <;> omega
  have c := q.1
  rw [k] at c
  exact f.direction _ _ c

end Ingress

end
end Gacs.Paper.Gap15
