module

public import Gacs.Paper.Gap15.PriorGrant

/-! G → 15.16 via 14.18. Compose the two-site installation argument without assuming survival, donor identity across time or the Frozen field. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
  {x : ℤ} {j : Bool} {u t a : Time}

namespace Protocol
variable (p₀ : Protocol p)
include p₀

/-- 14.18 at the installation of a healed member with
a supplied dark interval. The local rule and tests suffice for donor survival throughout the read lag and
actual siblinghood at the physical animation. -/
theorem together_from_dim (e : Ingress A x u t j) (m : (atCell A ⟨x,t⟩).kind = .member)
    (ground : Ground A) (early : 2*A.M.P.upper ≤ u)
    (dim : ∀ i, u < i+2*A.M.P.upper → i < t → ¬seenLetter A.M.L (A.h x i))
    (r : Checked A (near A x j) u t) (l : u ≤ t)
    (lag : t < u+A.M.P.upper) :
    (∀ i ∈ Set.Icc u t, (atCell A ⟨near A x j,i⟩).kind.live) ∧
    siblings (atCell A ⟨x,t⟩) (atCell A ⟨near A x j,t⟩) j := by
  obtain ⟨f,b,g⟩ := p₀.marked_from_dim e m ground early dim r l
  obtain ⟨_,_,donor,_,_⟩ := e.issued m p₀.heal
  have y := e.explainsAt
  simp only [issuer,m,reduceCtorEq,ite_false] at y
  have live : (A.F (A.h x t)).kind.live := by
    change (atCell A ⟨x,t⟩).kind.live
    simp [m,Kind.live]
  have addr := (inner_iff x _).mp ((placed x _ (p₀.table.place _ _ e.1 live)).1 m)
  have adj := y.2.2.1
  rw [e.observed.1] at adj
  have inside := Seventeen.donor_interior (j := j) (z := (A.F (A.h x t)).toCell)
    (v := (A.F (A.h (near A x j) u)).toCell) addr b adj
  have mem := donor.1
  have delay := donor.2.2.2.2.2.1
  change (p.repair (A.h (near A x j) u)).toActor.kind = .member at mem
  rw [p.actor] at mem
  have safe := g.safeMember ground p₀.kill p₀.renew mem inside e.observed.2 f
    (by rw [←p.actor]; exact delay) (lag.le.trans (add_le_add_right p₀.ratio _))
  exact ⟨fun _ h => safe.live _ h.1 h.2,
    Seventeen.together ground p₀.renew l y m addr mem b f safe⟩

/-- 14.18 at the installation of a healed member after
a reset. The local rule, tests and a chargeable recipient
delay suffice for donor survival throughout the read lag and
actual siblinghood at the physical animation. -/
theorem together (e : Ingress A x u t j) (m : (atCell A ⟨x,t⟩).kind = .member)
    (q : Vacated p₀.wait x a u) (r : Checked A (near A x j) u t) (l : u ≤ t)
    (lag : t < u+A.M.P.upper) :
    (∀ i ∈ Set.Icc u t, (atCell A ⟨near A x j,i⟩).kind.live) ∧
    siblings (atCell A ⟨x,t⟩) (atCell A ⟨near A x j,t⟩) j := by
  obtain ⟨z,f,_,_,_⟩ := e.issued m p₀.heal
  obtain ⟨early,dim⟩ := q.cover z f e.2.2.2 p₀.ratio
  exact p₀.together_from_dim e m q.ground (le_add_self.trans early) dim r l lag

end Protocol

end
end Gacs.Paper.Gap15
