module

public import Gacs.Paper.Gap15.Departure

/-! G → 15.16. Locate the real grantor at the instant D15.15 requires a weak left edge. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {x : ℤ} {n i k : ℕ} {o origin : ℤ} {u t : Time} {r q : Event}

/-- At a real installation, the right donor witnesses a D14.5
parent read with the actual previous value of the recipient. -/
theorem Ingress.parentAt (e : Ingress A x u t true)
    (m : (atCell A ⟨x,t⟩).kind = .member) (l : u < t) :
    animationRead A ⟨near A x true,u⟩ ⟨x,t⟩ true := by
  have y := e.rightParent
  simp only [issuer,m,reduceCtorEq,ite_false] at y
  refine ⟨rfl,⟨u,l,fun b c d => e.2.2.2 _ ⟨c.le,d⟩⟩,?_,e.1,y⟩
  exact m ▸ (by decide : Kind.member ≠ .germ)

/-- D15.15, the new-parent clause of the strong-sibling
relation on the left. The earlier read and simultaneous link
are different assertions about one actual switch. -/
def newLeft (A : Scene s S D) (y : ℤ) (t : Time) :=
  ∃ x u, u < t ∧ switch A.h x t ∧ animationRead A ⟨y,u⟩ ⟨x,t⟩ true ∧
    siblings (atCell A ⟨x,t⟩) (atCell A ⟨y,t⟩) true

namespace Boundary
variable {b : Boundary p n}

/-- The portion of the weak-boundary condition needed for
a new left child, together with the local tests for the moving
edge. The last instant is included when it is an exposed target. -/
structure Moving (b : Boundary p n) : Prop where
  departures : b.Departures
  weak : ∀ i ≤ n, ∀ t, b.time i < t → (t < b.time (i+1) ∨ (i = n ∧ t ≤ b.time (n+1))) →
    ¬newLeft A (b.site i) t
  tests : ∀ i ≤ n, ∀ u ∈ Set.Ico (b.time i) (b.time (i+1)), viewed A (b.site i) u
  guard : ∀ i ≤ n, ∀ v ∈ Set.Ioc (b.time i) b.endTime, switch A.h (b.site i) v →
    Fourteen.guard A.M A.h (b.site i) v true

/-- In the right-edge case the donor points to the left.
The child lies on the swept mesh of the corresponding prefix. -/
theorem Border.atRight (hi : i ≤ n) (c : b.Border o origin k i r q) (a : r.x = b.site i)
    (width : A.M.B = s.B) {j : Bool} (g : r.x = near A q.x j) :
    j = true ∧ mesh s ((b.beforeEnd hi).strip o) q.x := by
  have e := c.clear.2
  have w : b.site i = near A q.x j := a.symm.trans g
  cases j
  · simp [near,Ten.shift] at w
    omega
  · refine ⟨rfl,c.clear,?_⟩
    change (s.B:ℤ) ∣ b.site i-q.x
    rw [w]
    simp [near,Ten.shift,width]

/-- If the right donor survived from the read until
installation, the installation was inside the weak interval
or at its final exposed endpoint. -/
theorem Border.beforeExit (c : b.Border o origin k i r q) (a : r.x = b.site i)
    (z : t ≤ q.t) (l : ∀ y ∈ Set.Icc r.t t, (atCell A ⟨r.x,y⟩).kind.live) :
    t < b.time (i+1) ∨ (i = n ∧ t ≤ b.time (n+1)) := by
  rcases lt_or_ge t (b.time (i+1)) with e|e
  · exact Or.inl e
  obtain ⟨h,q₀⟩ := (c.atEnd a (e.trans z)).resolve_right
    (fun f => f (l _ ⟨c.span.2.le,e⟩))
  exact Or.inr ⟨h,z.trans q₀⟩

end Boundary

end
end Gacs.Paper.Gap15
