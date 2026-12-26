module

public import Gacs.Paper.S17.MemberStop

/-! G → 15.17. Preserve the full directed continuation reaching the observation site after a real missing-sibling edge. -/

@[expose] public section

namespace Gacs.Paper.Seventeen.Locus
open MeasureTheory Twelve Thirteen Fourteen Fifteen Gap15
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {S D : Type} {A : Scene s S D} {p : Gap15.Fields A}
   {a b t u v : Time} {x y z o : ℤ} {i m q : ℕ}

/-- A real exposed edge in the supporting colony. From the
ancestor to the edge the walk uses actual sibling bonds.
From the same ancestor to the final stamp the path uses
actual live columns and the donor reads that installed them. -/
structure Pursuit (A : Scene s S D) (o y : ℤ) (a t b : Time) where
  root : Event
  k : ℕ
  d : ℕ
  n : ℕ
  edge : ℤ
  dir : Bool
  covered : CoveredStart A o edge t dir
  near : 25*k ≤ s.Q
  gap : 0 < n
  short : n ≤ d
  walks : d ≤ k
  start : Approach A o root.x y t dir d
  towards : Approach A o edge y t dir n
  member : belonging A o root.x t
  domain : JoinedRun A o y edge t dir n root.x d
  held : heldFrom A o t root
  returns : Path A a o root ⟨y,b⟩ k

/-- The terminal pitch count does not exceed the initial one. -/
theorem JoinedRun.bound {j : Bool} {n : ℕ} (k : JoinedRun A o y z t j n x i) :
    n ≤ i := by
  induction k with
  | last => exact le_rfl
  | move _ _ _ _ ih => exact ih.trans (Nat.le_succ _)

/-- Each actual lateral bond can consume one unit of cut
clearance. No cost is assigned to the unvisited part. -/
theorem JoinedRun.moved {j : Bool} {n : ℕ} (k : JoinedRun A o y z t j n x i)
    (margin : away (atCell A ⟨x,t⟩) (m+(i-n))) :
    away (atCell A ⟨z,t⟩) m := by
  induction k with
  | last => simpa using margin
  | @move x i row _ kin rest ih =>
    have small := rest.bound
    apply ih
    have h := (link_facts _ _ _ kin).1
    unfold consistentTime common straddle layer cutPair at h
    unfold away at margin ⊢
    omega

namespace Pursuit
variable (r : Pursuit A o y a t b)

/-- The grant anchor need only pay for those bonds which
actually precede the exposed site in the row. -/
theorem paid (margin : away (atCell A ⟨r.root.x,t⟩) (m + (r.d-r.n))) :
    away (atCell A ⟨r.edge,t⟩) m := by
  exact r.domain.moved margin

/-- A simple sufficient payment using the full receipt count.
The actual orientation and directed distance are retained. -/
theorem reserve (margin : away (atCell A ⟨r.root.x,t⟩) (m+r.k)) :
    away (atCell A ⟨r.edge,t⟩) m := by
  apply r.paid
  have := r.walks
  unfold away at margin ⊢
  omega

end Pursuit

end
end Gacs.Paper.Seventeen.Locus
