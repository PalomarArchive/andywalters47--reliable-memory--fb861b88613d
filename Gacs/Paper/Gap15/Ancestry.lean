module

public import Gacs.Paper.Gap15.Ages

/-! G → 15.16. Keep actual predecessor paths when a swept point could defeat the age or kind test. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {G : OpenGap}
    {a b t u z : Time} {o x : ℤ} {k : ℕ} {j : Bool}

/-- A cleared position in the aligned part of a sweep. -/
def insideAfter (w : Sweep A G a b) (x : ℤ) (t : Time) :=
  mesh s G x ∧ w.date x ≤ t

/-- The edge from the actual read to the switch that produced
the observed letter. A vertical edge requires the same site.
A lateral edge requires the local animation explanation. -/
def fact (A : Scene s S D) (p q : Event) :=
  ∃ z, p.t+s.low/4 ≤ z ∧ z ≤ q.t ∧ switch A.h q.x z ∧ A.h q.x q.t = A.h q.x z ∧
  ((p.x = q.x ∧ producedAt A q.x p.t z ∧
    z < p.t+A.M.P.upper ∧ holdsUntil A q.x p.t z) ∨ ∃ j, p.x = near A q.x j ∧ Ingress A q.x p.t z j)

def anomalous (A : Scene s S D) (o : ℤ) (a : Time) (k : ℕ) (q : Event) :=
  (atCell A q).kind.live ∧ baseAt A q = o ∧ ¬young A a k q.x q.t

/-- The first arrival used by a particular ancestry, from a
site still outside the cleared region at the donor's read.
The child may be inspected later than its switch. -/
def Arrival (w : Sweep A G a b) (o : ℤ) (k : ℕ) (p q : Event) :=
  ¬insideAfter w p.x p.t ∧ insideAfter w q.x q.t ∧
  w.date q.x < p.t ∧ q.t ≤ b ∧ anomalous A o a k p ∧ anomalous A o a k q ∧
  ∃ z j, p.t+s.low/4 ≤ z ∧ z ≤ q.t ∧ switch A.h q.x z ∧ A.h q.x q.t = A.h q.x z ∧
    z < p.t+A.M.P.upper ∧ p.x = near A q.x j ∧ Ingress A q.x p.t z j

def OlderLink (w : Sweep A G a b) (o : ℤ) (k : ℕ) (p q : Event) :=
  insideAfter w p.x p.t ∧ insideAfter w q.x q.t ∧ q.t ≤ b ∧
    anomalous A o a k p ∧ anomalous A o a k q ∧ fact A p q

def FromArrival (w : Sweep A G a b) (o : ℤ) (k : ℕ) (q : Event) :=
  ∃ p r, Arrival w o k p r ∧ Relation.ReflTransGen (OlderLink w o k) r q

/-- The actual letter, age, and originating colony all agree
at the last producing switch and at the inspection time. -/
theorem same_letter (e : A.h x t = A.h x z) :
    atCell A ⟨x,t⟩ = atCell A ⟨x,z⟩ ∧
    baseAt A ⟨x,t⟩ = baseAt A ⟨x,z⟩ ∧ ageAt A ⟨x,t⟩ = ageAt A ⟨x,z⟩ := by
  simp [atCell,baseAt,ageAt,e]

/-- A lateral explanation for a non-young aligned point always
identifies a live non-young donor of exactly the same origin. -/
theorem Ingress.previous (r : Ingress A x u z j) (f : Table A) (B : A.M.B = s.B)
    (ut : u ≤ t) (e : A.h x t = A.h x z) (v : anomalous A o a k ⟨x,t⟩) :
    anomalous A o a k ⟨near A x j,u⟩ := by
  obtain ⟨l,h,y,w⟩ := r.copy f B
  obtain ⟨h₀,h₁,h₂⟩ := same_letter e
  exact ⟨l,h.trans (h₁.symm.trans v.2.1),fun b₀ =>
    v.2.2 (b₀.same ut (y.trans (congrArg (fun c : Cell s => c.kind) h₀.symm)) (w.trans h₂.symm))⟩

end
end Gacs.Paper.Gap15
