module

public import Gacs.Paper.S17.WholePort
public import Finish.RowOn
public import Finish.On.WholeCall

/-! CLAUDE_1, 23 December 2026. WholePort with the clocks read in the present window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

variable {s : Level} {L U : Layer} {r : Reader s L U} {h : History ℤ L.S}
    {a b t u v : Time} {x y z : ℤ}

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} (j : Stage p d)

/-- The pitch at the outward side is a genuine endpoint. Everywhere
else there is a physically present member with the expected sibling link. -/
theorem pitch_linkOn {k : ℕ} (g : k < j.s.Q) (row : rowOn j.r j.h x t) (r : Bool) :
    let z := Nineteen.place j.s x k
    endCell r (j.A.F (j.h z t)).toHead ∨
      (member j.A (near j.A z r) t ∧ neighborsAt j.A z r t ∧
        commonOn (j.A.F (j.h z t)).toCell (j.A.F (j.h (near j.A z r) t)).toCell ∧
        serene (j.A.F (j.h (near j.A z r) t)).toCell) := by
  dsimp only
  have idx : index (j.A.F (j.h (Nineteen.place j.s x k) t)).toHead = (k:ℤ) := row.1.2 k g
  cases r
  · cases k with
    | zero => left; exact idx
    | succ k =>
      right
      unfold Gap15.neighborsAt
      rw [(j.pitch_next x k).2]
      exact ⟨(row.2.2 k (Nat.lt_of_succ_lt g)).2,Thirteen.swap _ _ _ (row.1.1.2 k g),
        or_comm.mp (row.2.1.2 k g),(row.2.2 k (Nat.lt_of_succ_lt g)).1.2⟩
  by_cases b : k+1 < j.s.Q
  · right
    unfold Gap15.neighborsAt
    rw [(j.pitch_next x k).1]
    exact ⟨(row.2.2 (k+1) b).2,row.1.1.2 k b,row.2.1.2 k b,(row.2.2 (k+1) b).1.2⟩
  left
  change index (j.A.F (j.h (Nineteen.place j.s x k) t)).toHead = (j.s.Q:ℤ)-1
  rw [idx]
  omega

/-- The spatial guard turns those physical neighbors into the exact
ports seen in the writer. -/
theorem whole_readOn {k : ℕ} (g : k < j.s.Q) (row : rowOn j.r j.h x t)
    (guarded : guard j.M j.h (Nineteen.place j.s x k) t true) :
    innerPortsOn (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t)
      (Nineteen.place j.s x k)))) := by
  let i := j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t)
    (Nineteen.place j.s x k)))
  refine ⟨(row.2.2 k g).1.2,fun r => ?_⟩
  rcases j.pitch_linkOn g row r with endc|⟨other,sib,one⟩
  · exact Or.inl endc
  have see : i.adjacent r ∧ i.side r = j.cell (j.h (near j.A (Nineteen.place j.s x k) r) t) :=
    j.contact_on sib.2.2.2.1 (row.2.2 k g).2 other guarded
  refine Or.inr ⟨⟨see.1,?_⟩,?_,?_⟩
  · change siblings _ ((Control.actor (i.side r)).toCell) r
    rw [see.2]
    exact sib
  · change (i.side r).2.kind = _
    rw [see.2]
    exact other
  change commonOn _ ((Control.actor (i.side r)).toCell) ∧ serene ((Control.actor (i.side r)).toCell)
  rw [see.2]
  exact one

end Stage

end
end Gacs.Paper.Frontier
