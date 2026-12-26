module

public import Gacs.Paper.S17.TipRun

/-! §17.2. First installation copies the precise earlier donor age. -/

@[expose] public section

namespace Gacs.Paper.Seventeen
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene Ground)
open Gap15 (Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {r : Rims s} {f : Gap15.Fields A} {z : Issuer s A.M} {p : Portal s A.M}

open Gap15 (near)
open Fifteen (atCell)

/-- The original receipt proof with its age equality retained.
The donor may have been read before Purge. The marked flight
lets us use the same age at the later of Purge and that read. -/
theorem Entrance.donor_age (e : Entrance A x a b) (P : Protocol f) (q : Ground A)
    (c : FrontTests A x a t) (k : b ≤ t) (y : young A x a t) :
    ∃ j v, a ≤ v ∧ v < b ∧ member A (near A x j) v ∧ (atCell A ⟨x,b⟩).age = (atCell A ⟨near A x j,v⟩).age ∧
      innerAddr s ((atCell A ⟨x,b⟩).addr.val+sign j) := by
  obtain ⟨u,j,g,h,d⟩ := e.origin P.table q c k y
  have m : (atCell A ⟨x,b⟩).kind = .member := e.new
  obtain ⟨time,clean,r⟩ := past_ready c e.later k g.le h
  obtain ⟨latent,due,z,_,_⟩ := d.issued m P.heal
  have dim := preceding P.wait q clean latent due d.2.2.2 P.ratio
  obtain ⟨life,_⟩ := P.together_from_dim d m q time dim (r j) g.le h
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
  have copied := congrArg (fun x : Cell s => x.age) o.2.2.2.2
  rw [d.observed.1] at copied
  refine ⟨j,_,le_max_left a u,first,kept.1.trans donor,?_,adj ▸ addr⟩
  exact copied.trans kept.2.2.2.symm

end
end Gacs.Paper.Seventeen
