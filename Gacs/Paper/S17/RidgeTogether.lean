module

public import Gacs.Paper.S17.RidgeWindow

/-! §17.2. A second loss cannot be caused by separation from a surviving child. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}
variable {u : Time} {dir : Bool}

/-- Retention of this particular pair suffices to preserve
the grant. No condition on any third pitch after the birth. -/
theorem grant_joint (f : funded j.s) (on : k+1 < j.s.Q)
    (safe : j.watchedRow x u t)
    (got : received j.A (Seventeen.baseAt j.A x k) u a true ∨
       received j.A (Seventeen.baseAt j.A x (k+1)) u a false)
    (left : MemberRun j.A (Seventeen.baseAt j.A x k) a t)
    (right : MemberRun j.A (Seventeen.baseAt j.A x (k+1)) a t) :
    joint j.A x t k := by
  obtain ⟨_,_,meet,l,r⟩ := j.grant_open (b:=t) f left.first
    (safe _ (Nat.lt_of_succ_lt on)) (safe _ on) got
  exact (j.clocks f left right meet (l left) (r right)).kept meet

/-- Physical pairedness at the old donor after granting in
either direction, including its first pending call. -/
theorem grant_locked (f : funded j.s) (on : k < j.s.Q) (next : m < j.s.Q)
    (side : if dir then m=k+1 else k=m+1) (safe : j.watchedRow x u t)
    (got : received j.A (Seventeen.baseAt j.A x m) u a (!dir))
    (parent : MemberRun j.A (Seventeen.baseAt j.A x k) a t)
    (child : MemberRun j.A (Seventeen.baseAt j.A x m) a t) :
    Thirteen.paired (Control.cells (j.readControl (Seventeen.baseAt j.A x k) t)) dir := by
  let y := Seventeen.baseAt j.A x k
  have link : siblings (j.occupant y t) (j.occupant (Seventeen.baseAt j.A x m) t) dir := by
    cases dir
    · change k=m+1 at side
      subst k
      exact Thirteen.swap _ _ _ (grant_joint f on safe (Or.inl got) child parent)
    change m=k+1 at side
    subst m
    exact grant_joint f next safe (Or.inr got) parent child
  have near' : near j.A y dir = Seventeen.baseAt j.A x m := by
    unfold y
    cases dir
    · change k=m+1 at side
      subst k
      exact prior_site _ _ _
    change m=k+1 at side
    subst m
    exact forward_site _ _ _
  have peer := child.live _ ⟨child.first,le_rfl⟩
  rw [←near'] at peer link
  obtain ⟨adj,eq⟩ := j.contact_on link.2.2.2.1 (parent.live _ ⟨parent.first,le_rfl⟩) peer
    (parent.tests _ ⟨parent.first,le_rfl⟩)
  refine ⟨adj,?_⟩
  change siblings (j.occupant y t) ((j.readControl y t).side dir).2.repair.toCell dir
  change (j.readControl y t).side dir = _ at eq
  rw [eq]
  exact link
end Stage

end
end Gacs.Paper.Frontier
