module

public import Gacs.Paper.S17.TipPorts
public import Finish.RowOn
public import Finish.On.TipBand

/-! CLAUDE_1, 23 December 2026. TipPorts with the clocks read in the present window. -/

@[expose] public section

namespace Gacs.Paper.Frontier
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Gacs.Paper.Frontier.Shift]
open MeasureTheory Eleven SelfOrg Twelve Thirteen Fourteen Nineteen Twenty Seventeen
open scoped Classical ENNReal
noncomputable section

namespace Stage
open Fifteen Gap15
variable {p : Design} {d : ℝ} {j : Stage p d} {x : ℤ} {i m k : ℕ} {a b t v : Time}

/-- A missing outward neighbor requires no permission from
an unrelated colony. Every inward neighbor is an actual sibling. -/
theorem TipBandOn.links (q : j.TipBandOn x i (m+1) t) (on : tipIn j.s i m k) (r : Bool) :
    let z := Nineteen.place j.s x k
    endCell r (j.A.F (j.h z t)).toHead ∨
      (member j.A (near j.A z r) t ∧ Gap15.neighborsAt j.A z r t ∧
        commonOn (j.A.F (j.h z t)).toCell (j.A.F (j.h (near j.A z r) t)).toCell ∧
        serene (j.A.F (j.h (near j.A z r) t)).toCell) := by
  dsimp only
  have here := on.relax (Nat.le_succ _)
  have idx : Twelve.index (j.A.F (j.h (Nineteen.place j.s x k) t)).toHead = (k:ℤ) :=
    q.atPitch k here
  cases r
  · cases k with
    | zero => left;exact idx
    | succ k =>
      right
      have left : tipIn j.s i (m+1) k := by unfold tipIn around at on ⊢;omega
      unfold Gap15.neighborsAt
      rw [(j.pitch_next x k).2]
      exact ⟨q.life k left,Thirteen.swap _ _ _ (q.edge k left here),
        or_comm.mp (q.pair k left here),q.quiet k left⟩
  by_cases b : k+1 < j.s.Q
  · right
    have next : tipIn j.s i (m+1) (k+1) := by unfold tipIn around at on ⊢;omega
    unfold Gap15.neighborsAt
    rw [(j.pitch_next x k).1]
    exact ⟨q.life _ next,q.edge _ here next,q.pair _ here next,q.quiet _ next⟩
  left
  change Twelve.index (j.A.F (j.h (Nineteen.place j.s x k) t)).toHead = (j.s.Q:ℤ)-1
  rw [idx]
  have h := on.1
  omega

/-- The clipped links are exactly those consulted in the physical call. -/
theorem TipBandOn.ports_at (q : j.TipBandOn x i (m+1) t) (on : tipIn j.s i m k)
    (guarded : guard j.M j.h (Nineteen.place j.s x k) t true) :
    innerPortsOn (j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t)
      (Nineteen.place j.s x k)))) := by
  let i := j.take (ports j.M.L (Ten.neighborhood j.M.L j.M.B (atTime j.h t)
    (Nineteen.place j.s x k)))
  refine ⟨q.quiet k (on.relax (Nat.le_succ _)),fun r => ?_⟩
  rcases q.links on r with endc|⟨other,sib,one⟩
  · exact Or.inl endc
  have see : i.adjacent r ∧ i.side r = j.cell (j.h (near j.A (Nineteen.place j.s x k) r) t) :=
    j.contact_on sib.2.2.2.1 (q.life k (on.relax (Nat.le_succ _))) other guarded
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
