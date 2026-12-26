module

public import Gacs.Paper.S17.Cause

/-! Lemma 17.2(4–5) → §20.2. Attach each new address to a
strictly earlier neighbour in the same colony, even if several
recipients switch at the same date. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell Ground)
open Gap15 (near Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {f : Gap15.Fields A}

/-- The actual physical switch was issued by the donor in
the indicated direction, at the held read. -/
def received (A : Scene s S D) (x : ℤ) (a b : Time) (j : Bool) :=
  Entrance A x a b ∧ ∃ u, u < b ∧ b < u+A.M.P.upper ∧ Gap15.Ingress A x u b j

/-- Follow one first physical installation. Its parent lies
at the adjacent address and remains a member from a date
strictly before this switch until contact. -/
theorem Entrance.before (e : Entrance A x a b) (P : Protocol f) (q : Ground A)
    (c : FrontTests A x a t) (k : b ≤ t) (y : young A x a t) :
    ∃ j v, a ≤ v ∧ v < b ∧ member A (near A x j) v ∧ received A x a b j ∧
      innerAddr s ((atCell A ⟨x,b⟩).addr.val+sign j) ∧
      siblings (atCell A ⟨x,b⟩) (atCell A ⟨near A x j,b⟩) j := by
  obtain ⟨u,j,g,h,d⟩ := e.origin P.table q c k y
  have m : (atCell A ⟨x,b⟩).kind = .member := e.new
  obtain ⟨time,clean,r⟩ := past_ready c e.later k g.le h
  obtain ⟨latent,due,z,_,_⟩ := d.issued m P.heal
  have dim := preceding P.wait q clean latent due d.2.2.2 P.ratio
  obtain ⟨life,kin⟩ := P.together_from_dim d m q time dim (r j) g.le h
  obtain ⟨mark,addr,window⟩ := P.marked_from_dim d m q time dim (r j) g.le
  have o := d.explainsAt
  simp only [Gap15.issuer,m,reduceCtorEq,ite_false] at o
  have adj := o.2.2.1
  rw [d.observed.1] at adj
  have donor : (A.F (A.h (near A x j) u)).kind = .member := by
    rw [← f.actor]
    exact z.1
  have live : (A.F (A.h x b)).kind.live := by
    change (atCell A ⟨x,b⟩).kind.live
    simp [m,Kind.live]
  have inside := (inner_iff x _).mp ((placed x _ (P.table.place _ _ d.1 live)).1 m)
  have room := donor_interior (j := j) (z := (A.F (A.h x b)).toCell)
    (v := (A.F (A.h (near A x j) u)).toCell) inside addr adj
  have first := max_lt e.later g
  have R := window.flight first.le (fun v l => life v ⟨l.1,l.2.trans first.le⟩)
  have kept := retained_donor q R P.renew donor room mark (le_max_right a u)
  exact ⟨j,_,le_max_left a u,first,kept.1.trans donor,⟨e,u,g,h,d⟩,adj ▸ addr,kin⟩

end
end Gacs.Paper.Seventeen
