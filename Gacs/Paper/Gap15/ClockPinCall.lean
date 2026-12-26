module

public import Gacs.Paper.Gap15.ClockCohort

/-! G · §16.4 → §20.2. Propagate the freeze estimate across all sites of an occupied colony even across Finish. An incoming mark at an outermost pitch must also have been in the same address frame. -/

@[expose] public section

namespace Gacs.Paper.Frontier
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Fifteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ} {n k l m d : ℕ} {i j q : Event}

namespace Stage
variable {p : Design} {e : ℝ} (j : Stage p e)


variable {o : ℤ} {side : Bool}

theorem row_quiet (row : Nineteen.cohort j.r j.h o t) (l : k < j.s.Q)
    (guard : Fourteen.guard j.M j.h (Nineteen.place j.s o k) t true) :
    ¬exposed (Control.cells (j.inputAt (Nineteen.place j.s o k) t)) side := by
  intro h
  rcases j.cohort_port l row side with a|⟨other,sib,_⟩
  · exact h.2.2 (.inl ⟨(row.2 k l).2,a⟩)
  let i := j.inputAt (Nineteen.place j.s o k) t
  have see : i.adjacent side ∧
      i.side side = j.cell (j.h (Gap15.near j.A (Nineteen.place j.s o k) side) t) :=
    j.contact_on sib.2.2.2.1 (row.2 k l).2 other guard
  refine h.2.1 ⟨see.1,?_⟩
  change siblings _ ((Control.actor (i.side side)).toCell) side
  rw [see.2]
  exact sib

set_option maxHeartbeats 680000 in
theorem pin_source (row : Nineteen.cohort j.r j.h o t) (l : k < j.s.Q)
    (previous : ∀ x, resident j.r j.h o ⟨x,t⟩ →
        ¬shortPin side n (headAt j.r j.h ⟨x,t⟩).frozen) :
    let i := j.inputAt (Nineteen.place j.s o k) t
    Thirteen.paired (rows (Control.pulseRead i)) side →
      ¬shortPin side n ((Control.pulseRead i).side side).frozen := by
  intro i link
  let z := Nineteen.place j.s o k
  let y := Ten.shift z side j.M.B
  have adj : (j.inputAt z t).adjacent side = true := link.1
  have seen : (i.side side).2 = j.data y t := (nearby adj).2
  have read : (Control.cells i).side side = headAt j.r j.h ⟨y,t⟩ :=
    congrArg (fun z => z.repair.toCell) seen
  have sib : siblings (headAt j.r j.h ⟨z,t⟩) ((Control.cells i).side side) side := link.2
  have loc : y = z + sign side * j.s.B := (site_eq (s:=j.s) z side).symm
  change ¬shortPin side n ((Control.cells i).side side).frozen
  rw [read]
  rcases j.cohort_port l row side with edge|inside
  · have work := sib.2.2.1.resolve_right (end_no_split edge)
    rw [read] at sib work
    exact previous _ (same_base (s:=j.s) (r:=j.r) (h:=j.h) (j:=⟨z,t⟩) (i:=⟨y,t⟩)
      (o:=o) (u:=side) (j.cohort_resident row l) work loc sib)
  exact previous _ inside.2.2

end Stage

end
end Gacs.Paper.Frontier
