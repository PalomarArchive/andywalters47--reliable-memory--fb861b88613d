module

public import Gacs.Paper.Gap15.GermStop
public import Gacs.Paper.Gap15.Source

/-! G → 15.16. Use the longer post-growth margin to cover incoming germs from both sides. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n i : ℕ} {o origin : ℤ} {r q : Event}

namespace Boundary
variable {b : Boundary p n}

/-- The 14.15 cap is needed at both possible grantors,
including the rival at the fixed edge. -/
structure Rival (b : Boundary p n) (o : ℤ) : Prop where
  ready : A.M.P.upper ≤ b.time 0
  orders : germOrders A
  watch : ∀ u ∈ Set.Icc (b.time 0) (b.time (n+1)), viewed A (b.strip o).l u

/-- Active germ arrivals cannot violate the post-expansion
age allowance, whether or not the donor itself existed before
the sweep. No bound on lateral germ speed has been assumed. -/
theorem Border.member (f : Table A) (v : b.surveyed o) (w : b.Rival o)
    (hi : i ≤ n) (c : b.Border o origin (stopAt s) i r q)
    (obs : viewed A r.x r.t) :
    (atCell A q).kind = .member ∧ (atCell A r).kind = .member := by
  obtain ⟨t,j,_,_,_,e,_,m,d⟩ := c.act
  have start : b.time 0 ≤ r.t :=
    (b.time_mono (Nat.le_succ_of_le hi) (Nat.zero_le i)).trans c.span.1
  have a := v i hi
  have k : (atCell A r).kind = (atCell A ⟨q.x,t⟩).kind := by
    change (A.F (A.h r.x r.t)).kind = _
    rw [m]
    exact (d.copy f a.width).2.2.1
  rcases d.2.1 with ⟨g,_⟩|⟨y,_⟩
  · have live : (A.F (A.h r.x r.t)).kind.live := c.donor.1
    obtain ⟨_,_,_,written⟩ := recent_input a.ground obs live (w.ready.trans start)
    have wish := d.germWish g
    rw [←m] at wish
    have bound := w.orders.cap f written wish.1 wish.2
    apply False.elim
    exact c.donor.2.2 ⟨k.trans g,0,by simpa using start,by simpa [ageAt,atCell] using bound⟩
  exact ⟨(congrArg (fun z : Cell s => z.kind) (same_letter e).1).trans y,k.trans y⟩

end Boundary

end
end Gacs.Paper.Gap15
