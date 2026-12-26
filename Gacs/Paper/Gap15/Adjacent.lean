module

public import Gacs.Paper.Gap15.Renewal

/-! G, §§15.12 and 15.16. See both neighbors of the last unmarked clearance at actual stored letters. -/

@[expose] public section

namespace Gacs.Paper.Gap15

open MeasureTheory Eleven Twelve Thirteen Fourteen Fifteen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Fields A}
    {n : ℕ} {b : Boundary p n}

variable {x : ℤ} {a b₀ t i z r : Time} {j : Bool}

/-- Neighbor position at the physical spacing, not a possibly
masked or nonadjacent observation. -/
def neighborsAt (A : Scene s S D) (x : ℤ) (j : Bool) (t : Time) :=
  siblings (atCell A ⟨x,t⟩) (atCell A ⟨near A x j,t⟩) j

/-- Recover the renewal test through a date strictly inside
a dwell, with no assumption on the number of switches. -/
theorem Resident.inherit (c : Resident p x a b₀) (l : a ≤ b₀) (obs : viewed A x b₀)
    (ready : A.M.P.upper ≤ b₀) (e : surfaceAt p x b₀)
    (f : (p.repair (A.h x b₀)).decaying = false) :
    ((p.repair (A.h x a)).decaying = false ∧ loadAt p ⟨x,b₀⟩ = loadAt p ⟨x,a⟩) ∨
    ∃ i z r, a < i ∧ r ≤ b₀ ∧ Reopen p x i z r := by
  have k : (A.F (A.h x b₀)).kind.live := by
    have q : (A.F (A.h x b₀)).kind = .member := c.live _ ⟨l,le_rfl⟩
    rw [q]; trivial
  obtain ⟨s₀,h,g,d⟩ := recent_live c.ground obs k ready
  obtain ⟨t,m,y,_,q⟩ := latest c.ground.regular.right c.ground.regular.finite x b₀
  obtain ⟨w⟩ := enumerate c.ground.regular.finite c.start y (q _ l c.start)
  refine Resident.renewal w m e f (g.trans_le (add_le_add_left (q _ h d) _)) ?_ c
  intro v g₀
  by_contra ne
  obtain ⟨s₁,a₁,u,f₁⟩ := change_between c.ground.regular.right g₀.1 ne
  exact a₁.not_ge (q s₁ (u.trans g₀.2) f₁)

/-- The last nonexposed observation at an ordinary interior
member sees real physical siblings on both sides. If its input
counter was zero, both neighbors' counters were zero too. -/
theorem Reopen.pair (h : Reopen p x i z r)
    (k : (atCell A ⟨x,i⟩).kind = .member)
    (l : 0 < addrAt A ⟨x,i⟩) (e : addrAt A ⟨x,i⟩+1 < s.Q) (j : Bool) :
    neighborsAt A x j i ∧ loadAt p ⟨near A x j,i⟩ ≤ loadAt p ⟨x,i⟩ := by
  let u := Fields.nearby (A := A) x i
  have here : (repairCells (p.input u)).center = atCell A ⟨x,i⟩ := by
    change (p.repair u.center).toActor.toCell = _
    rw [p.actor]; rfl
  have a : Thirteen.paired (repairCells (p.input u)) j := by
    by_contra v
    exact h.notOpen ⟨j,by rw [here,k]; trivial,v,by rw [here]; exact noEnd k l e j⟩
  have eq : u.side j = A.h (near A x j) i := contactSite (A := A) a.1
  have there : (repairCells (p.input u)).side j = atCell A ⟨near A x j,i⟩ := by
    change (p.repair (u.side j)).toActor.toCell = _
    rw [p.actor,eq]; rfl
  refine ⟨by unfold neighborsAt; rw [←here,←there]; exact a.2,?_⟩
  by_contra! large
  refine h.low ⟨j,fun q => ?_,?_⟩
  · have w : legitimate (repairCells (p.input u)).center j := Or.inl q
    rw [here] at w
    exact noEnd k l e j w
  change loadAt p ⟨x,i⟩ < (p.repair (u.side j)).healing.val
  rw [eq]; exact large

end
end Gacs.Paper.Gap15
