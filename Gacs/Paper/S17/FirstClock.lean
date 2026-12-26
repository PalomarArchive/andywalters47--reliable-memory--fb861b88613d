module

public import Gacs.Paper.S17.Before

/-! §17.2 → grantRead. An installing donor and its child cannot carry an age-changing read through their first joint. -/

@[expose] public section

namespace Gacs.Paper.Seventeen

open MeasureTheory Eleven Twelve Thirteen Fourteen
open scoped Classical ENNReal
noncomputable section

open Fifteen (Scene atCell Ground)
open Gap15 (near Protocol)
variable {s : Level} {S D : Type} {A : Scene s S D} {x : ℤ} {a t b : Time}
    {f : Gap15.Fields A} {j : Bool}

/-- The grant supplies the exact common clock opening, including
a still marked non-end donor and the recipient's invisible port
through the entire last upper dwell before installation. -/
structure AtGrant (A : Scene s S D) (x : ℤ) (b : Time) (j : Bool) : Prop where
  child : member A x b
  parent : member A (near A x j) b
  joint : siblings (atCell A ⟨x,b⟩) (atCell A ⟨near A x j,b⟩) j
  marked : (A.F (A.h (near A x j) b)).frozen.val ≠ 0
  inward : ¬endCell (!j) (A.F (A.h (near A x j) b)).toHead
  prior : ∀ u, b < u+A.M.P.upper → u < b →
    ¬seenLetter A.M.L (A.h (near A (near A x j) (!j)) u)

/-- Physical observation and the donor's retained mark suffice,
including when two independent grants occur on the same date.
The particular paid witness of receipt fixes the issuing side. -/
theorem at_grant (e : received A x a b j) (P : Protocol f) (q : Ground A)
    (c : FrontTests A x a t) (k : b ≤ t) : AtGrant A x b j := by
  obtain ⟨e,u,g,h,d⟩ := e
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
  have R := window.flight le_rfl life
  obtain ⟨marked,kept⟩ := retained_mark q R P.renew donor room mark g.le
  refine ⟨m,kept.1.trans donor,kin,marked,?_,fun v i l => window.hidden _ (g.trans i) l⟩
  unfold endCell index
  rw [kept.2.1]
  exact room

end
end Gacs.Paper.Seventeen
